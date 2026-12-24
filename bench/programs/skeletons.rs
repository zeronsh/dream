use std::arch::x86_64::*;
use std::time::Instant;

const SKELETONS: usize = 500;
const JOINTS: usize = 64;
const CLIPS: usize = 8;
const KEYS: usize = 32;
const VERTICES: usize = 400;

#[derive(Clone, Copy)]
struct Pose {
    qx: [f32; JOINTS],
    qy: [f32; JOINTS],
    qz: [f32; JOINTS],
    qw: [f32; JOINTS],
    tx: [f32; JOINTS],
    ty: [f32; JOINTS],
    tz: [f32; JOINTS],
}

#[derive(Clone, Copy)]
struct Matrix {
    xy: __m256,
    zw: __m256,
}

#[derive(Clone, Copy)]
struct Vertex {
    place: [f32; 3],
    normal: [f32; 3],
    weights: [f32; 4],
    joints: [u32; 4],
}

#[derive(Clone, Copy)]
struct Skinned {
    place: [f32; 4],
    normal: [f32; 4],
}

struct Actor {
    clip: usize,
    at: f32,
    speed: f32,
    x: f32,
    z: f32,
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

const REST: Pose =
    Pose { qx: [0.0; JOINTS], qy: [0.0; JOINTS], qz: [0.0; JOINTS], qw: [1.0; JOINTS], tx: [0.0; JOINTS], ty: [0.0; JOINTS], tz: [0.0; JOINTS] };

fn sample(out: &mut Pose, a: &Pose, b: &Pose, t: f32) {
    for j in 0..JOINTS {
        let dot = a.qx[j] * b.qx[j] + a.qy[j] * b.qy[j] + a.qz[j] * b.qz[j] + a.qw[j] * b.qw[j];
        let (u, s) = (if dot < 0.0 { -t } else { t }, 1.0 - t);
        let (x, y) = (a.qx[j] * s + b.qx[j] * u, a.qy[j] * s + b.qy[j] * u);
        let (z, w) = (a.qz[j] * s + b.qz[j] * u, a.qw[j] * s + b.qw[j] * u);
        let unit = 1.0 / (x * x + y * y + z * z + w * w).sqrt();
        out.qx[j] = x * unit;
        out.qy[j] = y * unit;
        out.qz[j] = z * unit;
        out.qw[j] = w * unit;
        out.tx[j] = a.tx[j] + (b.tx[j] - a.tx[j]) * t;
        out.ty[j] = a.ty[j] + (b.ty[j] - a.ty[j]) * t;
        out.tz[j] = a.tz[j] + (b.tz[j] - a.tz[j]) * t;
    }
}

fn wide(v: [f32; 8]) -> __m256 {
    unsafe { _mm256_loadu_ps(v.as_ptr()) }
}

fn local_matrix(p: &Pose, j: usize) -> Matrix {
    let (x, y, z, w) = (p.qx[j], p.qy[j], p.qz[j], p.qw[j]);
    let (x2, y2, z2) = (x + x, y + y, z + z);
    let (xx, yy, zz) = (x * x2, y * y2, z * z2);
    let (xy, xz, yz) = (x * y2, x * z2, y * z2);
    let (wx, wy, wz) = (w * x2, w * y2, w * z2);
    Matrix {
        xy: wide([1.0 - (yy + zz), xy + wz, xz - wy, 0.0, xy - wz, 1.0 - (xx + zz), yz + wx, 0.0]),
        zw: wide([xz + wy, yz - wx, 1.0 - (xx + yy), 0.0, p.tx[j], p.ty[j], p.tz[j], 1.0]),
    }
}

#[inline(always)]
fn two_columns(a: Matrix, b: __m256) -> __m256 {
    unsafe {
        let (x, y) = (_mm256_permute2f128_ps::<0x00>(a.xy, a.xy), _mm256_permute2f128_ps::<0x11>(a.xy, a.xy));
        let (z, w) = (_mm256_permute2f128_ps::<0x00>(a.zw, a.zw), _mm256_permute2f128_ps::<0x11>(a.zw, a.zw));
        let sum = _mm256_mul_ps(x, _mm256_permute_ps::<0x00>(b));
        let sum = _mm256_fmadd_ps(y, _mm256_permute_ps::<0x55>(b), sum);
        let sum = _mm256_fmadd_ps(z, _mm256_permute_ps::<0xaa>(b), sum);
        _mm256_fmadd_ps(w, _mm256_permute_ps::<0xff>(b), sum)
    }
}

#[inline(always)]
fn product(a: Matrix, b: Matrix) -> Matrix {
    Matrix { xy: two_columns(a, b.xy), zw: two_columns(a, b.zw) }
}

fn animate(actor: &mut Actor, clips: &[Pose], parents: &[u32; JOINTS], unbind: &[Matrix; JOINTS], skin: &mut [Matrix; JOINTS], dt: f32) {
    let last = (KEYS - 1) as f32;
    actor.at += actor.speed * dt;
    if actor.at >= last {
        actor.at -= last;
    }
    let key = actor.at as usize;
    let t = actor.at - key as f32;
    let keys = &clips[actor.clip * KEYS..(actor.clip + 1) * KEYS];
    let mut pose = REST;
    sample(&mut pose, &keys[key], &keys[key + 1], t);
    pose.tx[0] += actor.x;
    pose.tz[0] += actor.z;
    let mut world = [local_matrix(&pose, 0); JOINTS];
    for j in 1..JOINTS {
        world[j] = product(world[parents[j] as usize], local_matrix(&pose, j));
    }
    for j in 0..JOINTS {
        skin[j] = product(world[j], unbind[j]);
    }
}

fn skin(mesh: &[Vertex], out: &mut [Skinned], joints: &[Matrix; JOINTS]) {
    for (v, out) in mesh.iter().zip(out) {
        let [a, b, c, d] = v.joints.map(|j| &joints[j as usize]);
        unsafe {
            let [wa, wb, wc, wd] = v.weights.map(|w| _mm256_set1_ps(w));
            let (xy, zw) = (_mm256_mul_ps(a.xy, wa), _mm256_mul_ps(a.zw, wa));
            let (xy, zw) = (_mm256_fmadd_ps(b.xy, wb, xy), _mm256_fmadd_ps(b.zw, wb, zw));
            let (xy, zw) = (_mm256_fmadd_ps(c.xy, wc, xy), _mm256_fmadd_ps(c.zw, wc, zw));
            let (xy, zw) = (_mm256_fmadd_ps(d.xy, wd, xy), _mm256_fmadd_ps(d.zw, wd, zw));
            let (x, y) = (_mm256_castps256_ps128(xy), _mm256_extractf128_ps::<1>(xy));
            let (z, w) = (_mm256_castps256_ps128(zw), _mm256_extractf128_ps::<1>(zw));
            let place = _mm_fmadd_ps(x, _mm_set1_ps(v.place[0]), w);
            let place = _mm_fmadd_ps(y, _mm_set1_ps(v.place[1]), place);
            let place = _mm_fmadd_ps(z, _mm_set1_ps(v.place[2]), place);
            let normal = _mm_mul_ps(x, _mm_set1_ps(v.normal[0]));
            let normal = _mm_fmadd_ps(y, _mm_set1_ps(v.normal[1]), normal);
            let normal = _mm_fmadd_ps(z, _mm_set1_ps(v.normal[2]), normal);
            _mm_storeu_ps(out.place.as_mut_ptr(), place);
            _mm_storeu_ps(out.normal.as_mut_ptr(), normal);
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(30, |a| a.parse().unwrap());
    let mut random = Random(88172645463325252);
    let mut parents = [0u32; JOINTS];
    let mut bind_y = [1.0f32; JOINTS];
    let none = Matrix { xy: wide([0.0; 8]), zw: wide([0.0; 8]) };
    let mut unbind = [none; JOINTS];
    for j in 0..JOINTS {
        if j > 0 {
            parents[j] = (j as u64 - 1 - random.draw() % j.min(3) as u64) as u32;
            bind_y[j] = bind_y[parents[j] as usize] + 0.1;
        }
        unbind[j] = Matrix { xy: wide([1.0, 0.0, 0.0, 0.0, 0.0, 1.0, 0.0, 0.0]), zw: wide([0.0, 0.0, 1.0, 0.0, 0.0, -bind_y[j], 0.0, 1.0]) };
    }
    let mut clips = vec![REST; CLIPS * KEYS];
    for p in &mut clips {
        for j in 0..JOINTS {
            let (x, y, z) = (random.between(-0.3, 0.3), random.between(-0.3, 0.3), random.between(-0.3, 0.3));
            let w = if random.draw() >> 63 == 1 { 1.0 } else { -1.0 };
            let unit = 1.0 / (x * x + y * y + z * z + w * w).sqrt();
            p.qx[j] = x * unit;
            p.qy[j] = y * unit;
            p.qz[j] = z * unit;
            p.qw[j] = w * unit;
            p.tx[j] = random.between(-0.02, 0.02);
            p.ty[j] = if j == 0 { 1.0 } else { 0.1 };
            p.tz[j] = random.between(-0.02, 0.02);
        }
    }
    let mut mesh = Vec::with_capacity(VERTICES);
    for _ in 0..VERTICES {
        let (x, y, z) = (random.between(-1.0, 1.0), random.between(-1.0, 1.0), random.between(0.1, 1.0));
        let unit = 1.0 / (x * x + y * y + z * z).sqrt();
        let place = [random.between(-0.2, 0.2), random.between(0.0, 2.0), random.between(-0.2, 0.2)];
        let mut v = Vertex { place, normal: [x * unit, y * unit, z * unit], weights: [0.0; 4], joints: [0; 4] };
        let mut left = 1.0;
        for k in 0..4 {
            v.joints[k] = (random.draw() % JOINTS as u64) as u32;
            v.weights[k] = if k == 3 { left } else { left * 0.5 };
            left -= v.weights[k];
        }
        mesh.push(v);
    }
    let mut actors = Vec::with_capacity(SKELETONS);
    for _ in 0..SKELETONS {
        let clip = (random.draw() % CLIPS as u64) as usize;
        let (at, speed) = (random.between(0.0, 30.0), random.between(20.0, 40.0));
        actors.push(Actor { clip, at, speed, x: random.between(-50.0, 50.0), z: random.between(-50.0, 50.0) });
    }
    let mut skins = vec![[none; JOINTS]; SKELETONS];
    let mut skinned = vec![Skinned { place: [0.0; 4], normal: [0.0; 4] }; SKELETONS * VERTICES];
    let (mut total, mut worst) = (0, 0);
    for frame in 0..frames {
        let start = Instant::now();
        for (actor, skin) in actors.iter_mut().zip(&mut skins) {
            animate(actor, &clips, &parents, &unbind, skin, 1.0 / 60.0);
        }
        for (out, joints) in skinned.chunks_exact_mut(VERTICES).zip(&skins) {
            skin(&mesh, out, joints);
        }
        let spent = start.elapsed().as_nanos() as u64;
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    let (mut sum, mut highest) = (0u64, 0.0f32);
    for v in &skinned {
        let [a, b, c, _] = v.place.map(|x| x.to_bits() as u64);
        let [d, e, f, _] = v.normal.map(|x| x.to_bits() as u64);
        for word in [a << 32 | b, c << 32 | d, e << 32 | f] {
            sum = (sum ^ word).wrapping_mul(0x100000001b3);
        }
        highest = highest.max(v.place[1]);
    }
    println!("highest {highest:.4} vertices {sum:016x}");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", total / (frames.max(2) as u64 - 1));
    }
}
