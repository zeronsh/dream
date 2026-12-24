use std::time::{Duration, Instant};

const ROOM: usize = 262144;
const EMITTERS: usize = 16;
const RATE: usize = 208;
const START: usize = 200000;
const STEP: f32 = 0.0166666675;
const GRAVITY: f32 = -9.8;
const DRAG: f32 = 0.6;
const PULL: f32 = 60.0;

struct Random {
    state: u32,
}

impl Random {
    fn unit(&mut self) -> f32 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 17;
        self.state ^= self.state << 5;
        (self.state >> 8) as f32 * 0.000000059604645
    }
    fn around(&mut self, width: f32) -> f32 {
        (self.unit() * 2.0 - 1.0) * width
    }
}

struct Emitter {
    x: f32,
    y: f32,
    z: f32,
    spread: f32,
    lift: f32,
    random: Random,
}

struct Particles {
    count: usize,
    x: Vec<f32>,
    y: Vec<f32>,
    z: Vec<f32>,
    vx: Vec<f32>,
    vy: Vec<f32>,
    vz: Vec<f32>,
    age: Vec<f32>,
    rate: Vec<f32>,
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Instance {
    x: f32,
    y: f32,
    z: f32,
    size: f32,
    color: u32,
}

struct Attractor {
    x: f32,
    y: f32,
    z: f32,
    pull: f32,
}

fn emit(p: &mut Particles, from: &mut Emitter, wanted: usize) {
    let start = p.count;
    let end = (start + wanted).min(ROOM);
    let (x, y, z) = (&mut p.x[start..end], &mut p.y[start..end], &mut p.z[start..end]);
    let (vx, vy, vz) = (&mut p.vx[start..end], &mut p.vy[start..end], &mut p.vz[start..end]);
    let (age, rate) = (&mut p.age[start..end], &mut p.rate[start..end]);
    for i in 0..end - start {
        x[i] = from.x + from.random.around(0.5);
        y[i] = from.y;
        z[i] = from.z + from.random.around(0.5);
        vx[i] = from.random.around(from.spread);
        vy[i] = from.lift * (0.75 + from.random.unit() * 0.5);
        vz[i] = from.random.around(from.spread);
        age[i] = 0.0;
        rate[i] = 0.5 + from.random.unit() * 1.0;
    }
    p.count = end;
}

fn push(p: &mut Particles, to: Attractor) {
    let n = p.count;
    let (x, y, z) = (&p.x[..n], &p.y[..n], &p.z[..n]);
    let (vx, vy, vz) = (&mut p.vx[..n], &mut p.vy[..n], &mut p.vz[..n]);
    let keep = 1.0 - DRAG * STEP;
    for i in 0..n {
        let (dx, dy, dz) = (to.x - x[i], to.y - y[i], to.z - z[i]);
        let square = dx * dx + dy * dy + dz * dz + 4.0;
        let force = to.pull / (square * square.sqrt()) * STEP;
        vx[i] = (vx[i] + dx * force) * keep;
        vy[i] = (vy[i] + dy * force + GRAVITY * STEP) * keep;
        vz[i] = (vz[i] + dz * force) * keep;
    }
}

fn travel(p: &mut Particles) {
    let n = p.count;
    let (x, y, z) = (&mut p.x[..n], &mut p.y[..n], &mut p.z[..n]);
    let (vx, vy, vz) = (&p.vx[..n], &mut p.vy[..n], &p.vz[..n]);
    let (age, rate) = (&mut p.age[..n], &p.rate[..n]);
    for i in 0..n {
        x[i] += vx[i] * STEP;
        let next = y[i] + vy[i] * STEP;
        vy[i] = if next < 0.0 { vy[i] * -0.5 } else { vy[i] };
        y[i] = if next < 0.0 { 0.0 } else { next };
        z[i] += vz[i] * STEP;
        age[i] += rate[i] * STEP;
    }
}

fn compact(p: &mut Particles) {
    let n = p.count;
    let (x, y, z) = (&mut p.x[..n], &mut p.y[..n], &mut p.z[..n]);
    let (vx, vy, vz) = (&mut p.vx[..n], &mut p.vy[..n], &mut p.vz[..n]);
    let (age, rate) = (&mut p.age[..n], &mut p.rate[..n]);
    let mut kept = 0;
    for i in 0..n {
        x[kept] = x[i];
        y[kept] = y[i];
        z[kept] = z[i];
        vx[kept] = vx[i];
        vy[kept] = vy[i];
        vz[kept] = vz[i];
        rate[kept] = rate[i];
        let alive = age[i] < 1.0;
        age[kept] = age[i];
        kept += alive as usize;
    }
    p.count = kept;
}

fn draw(p: &Particles, out: &mut [Instance]) {
    let n = p.count;
    let (x, y, z, age) = (&p.x[..n], &p.y[..n], &p.z[..n], &p.age[..n]);
    let out = &mut out[..n];
    for i in 0..n {
        let t = age[i];
        let left = 1.0 - t;
        let red = 255.0 * left + 60.0 * t;
        let green = 220.0 * left * left + 40.0 * t;
        let blue = 120.0 * left * left * left + 90.0 * t;
        let alpha = 255.0 * left;
        let color = unsafe {
            red.to_int_unchecked::<i32>()
                | green.to_int_unchecked::<i32>() << 8
                | blue.to_int_unchecked::<i32>() << 16
                | alpha.to_int_unchecked::<i32>() << 24
        };
        out[i] = Instance { x: x[i], y: y[i], z: z[i], size: 0.1 + t * 0.4, color: color as u32 };
    }
}

fn mix(sum: u64, values: &[f32]) -> u64 {
    values.iter().fold(sum, |sum, v| sum.wrapping_mul(31).wrapping_add(v.to_bits() as u64))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: u32 = args.get(1).map_or(30, |a| a.parse().unwrap_or(1));
    let timed = args.len() > 2;
    let floats = || vec![0.0f32; ROOM];
    let mut p = Particles {
        count: 0,
        x: floats(),
        y: floats(),
        z: floats(),
        vx: floats(),
        vy: floats(),
        vz: floats(),
        age: floats(),
        rate: floats(),
    };
    let mut emitters: Vec<Emitter> = (0..EMITTERS)
        .map(|i| Emitter {
            x: (i % 4) as f32 * 10.0 - 15.0,
            y: 1.0,
            z: (i / 4) as f32 * 10.0 - 15.0,
            spread: 2.0 + (i % 3) as f32,
            lift: 8.0 + (i % 5) as f32 * 2.0,
            random: Random { state: 2463534242u32.wrapping_add((i as u32).wrapping_mul(2654435769)) },
        })
        .collect();
    let mut instances = vec![Instance { x: 0.0, y: 0.0, z: 0.0, size: 0.0, color: 0 }; ROOM];
    for e in &mut emitters {
        emit(&mut p, e, START / EMITTERS);
    }
    let mut spread = Random { state: 88172645 };
    for i in 0..p.count {
        p.age[i] = spread.unit();
    }
    let mut drawn = 0u64;
    let (mut total, mut worst) = (Duration::ZERO, Duration::ZERO);
    for frame in 0..frames {
        let start = Instant::now();
        for e in &mut emitters {
            emit(&mut p, e, RATE);
        }
        push(&mut p, Attractor { x: (frame % 40) as f32 - 20.0, y: 12.0, z: 5.0, pull: PULL });
        travel(&mut p);
        compact(&mut p);
        draw(&p, &mut instances);
        drawn += p.count as u64;
        let spent = start.elapsed();
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    let n = p.count;
    let mut sum = mix(mix(mix(0, &p.x[..n]), &p.y[..n]), &p.z[..n]);
    sum = mix(mix(mix(sum, &p.vx[..n]), &p.vy[..n]), &p.vz[..n]);
    sum = mix(mix(sum, &p.age[..n]), &p.rate[..n]);
    let mut seen = 0u64;
    for i in &instances[..n] {
        for part in [i.x.to_bits(), i.size.to_bits(), i.color] {
            seen = seen.wrapping_mul(31).wrapping_add(part as u64);
        }
    }
    println!("alive {n} drawn {drawn}");
    println!("{sum:016x} {seen:016x}");
    if timed {
        let counted = (frames.max(2) - 1) as u128;
        eprintln!("frames {} mean {} worst {}", frames, total.as_nanos() / counted, worst.as_nanos());
    }
}
