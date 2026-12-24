use std::time::{Duration, Instant};

const OBJECTS: usize = 100000;
const WORLD: f32 = 400.0;
const FAR: f32 = 500.0;
const LAYERS: u32 = 8;
const TURN_COS: f32 = 0.99955003;
const TURN_SIN: f32 = 0.0299955;

struct Random {
    state: u64,
}

impl Random {
    fn next(&mut self) -> u32 {
        self.state ^= self.state << 13;
        self.state ^= self.state >> 7;
        self.state ^= self.state << 17;
        (self.state >> 32) as u32
    }
    fn below(&mut self, limit: u32) -> u32 {
        ((self.next() as u64).wrapping_mul(limit as u64) >> 32) as u32
    }
    fn unit(&mut self) -> f32 {
        (self.next() >> 8) as f32 * 0.000000059604645
    }
}

struct Plane {
    x: f32,
    y: f32,
    z: f32,
    away: f32,
}

#[derive(Clone, Copy)]
struct Camera {
    x: f32,
    z: f32,
    ahead_x: f32,
    ahead_z: f32,
}

struct Bounds {
    x: Vec<f32>,
    y: Vec<f32>,
    z: Vec<f32>,
    radius: Vec<f32>,
    wide: Vec<f32>,
    high: Vec<f32>,
    deep: Vec<f32>,
}

#[derive(Clone, Copy)]
struct Look {
    material: u16,
    mesh: u16,
}

#[derive(Clone, Copy)]
struct Matrix {
    cells: [f32; 12],
}

#[derive(Clone, Copy)]
struct Item {
    key: u64,
    object: u32,
}

#[derive(Clone, Copy)]
struct Batch {
    material: u16,
    mesh: u16,
    first: u32,
    count: u32,
}

fn frustum(camera: &Camera) -> [Plane; 6] {
    let (fx, fz) = (camera.ahead_x, camera.ahead_z);
    let (rx, rz) = (-fz, fx);
    let (cosine, sine) = (0.8, 0.6);
    let through = |x: f32, y: f32, z: f32, push: f32| Plane { x, y, z, away: push - (x * camera.x + z * camera.z) };
    [
        through(fx, 0.0, fz, -0.5),
        through(-fx, 0.0, -fz, FAR),
        through(fx * sine + rx * cosine, 0.0, fz * sine + rz * cosine, 0.0),
        through(fx * sine - rx * cosine, 0.0, fz * sine - rz * cosine, 0.0),
        through(fx * sine, cosine, fz * sine, 0.0),
        through(fx * sine, -cosine, fz * sine, 0.0),
    ]
}

fn cull_spheres(bounds: &Bounds, planes: &[Plane; 6], inside: &mut [u8]) {
    let n = inside.len();
    let (x, y, z, radius) = (&bounds.x[..n], &bounds.y[..n], &bounds.z[..n], &bounds.radius[..n]);
    for i in 0..n {
        let mut seen = true;
        for p in planes {
            seen &= p.x * x[i] + p.y * y[i] + p.z * z[i] + p.away > -radius[i];
        }
        inside[i] = seen as u8;
    }
}

fn gather(inside: &[u8], visible: &mut [u32]) -> usize {
    let n = inside.len();
    let out = &mut visible[..n];
    let mut count = 0;
    for i in 0..n {
        out[count] = i as u32;
        count += inside[i] as usize;
    }
    count
}

fn cull_boxes(bounds: &Bounds, planes: &[Plane; 6], visible: &mut [u32]) -> usize {
    let mut count = 0;
    for at in 0..visible.len() {
        let object = visible[at];
        let i = object as usize;
        let (x, y, z) = (bounds.x[i], bounds.y[i], bounds.z[i]);
        let (wide, high, deep) = (bounds.wide[i], bounds.high[i], bounds.deep[i]);
        let mut seen = true;
        for p in planes {
            let reach = p.x.abs() * wide + p.y.abs() * high + p.z.abs() * deep;
            seen &= p.x * x + p.y * y + p.z * z + p.away > -reach;
        }
        visible[count] = object;
        count += seen as usize;
    }
    count
}

fn make_keys(bounds: &Bounds, looks: &[Look], camera: &Camera, visible: &[u32], items: &mut [Item]) {
    for (&object, item) in visible.iter().zip(items) {
        let i = object as usize;
        let ahead = (bounds.x[i] - camera.x) * camera.ahead_x + (bounds.z[i] - camera.z) * camera.ahead_z;
        let near = if ahead > 0.0 { ahead } else { 0.0 };
        let depth = unsafe { (near * (16777215.0 / (FAR * 2.0))).to_int_unchecked::<i32>() } as u32 as u64;
        let look = looks[i];
        let layer = look.material as u32 % LAYERS;
        let state = (look.material as u64) << 12 | look.mesh as u64;
        let key = if layer == LAYERS - 1 { 1 << 63 | (0xff_ffff - depth) << 24 | state } else { (layer as u64) << 60 | state << 24 | depth };
        *item = Item { key, object };
    }
}

fn radix_sort(items: &mut [Item], spare: &mut [Item], counts: &mut [[u32; 256]; 8]) -> bool {
    let n = items.len();
    let spare = &mut spare[..n];
    *counts = [[0; 256]; 8];
    for item in items.iter() {
        for digit in 0..8 {
            counts[digit][(item.key >> (digit * 8) & 255) as usize] += 1;
        }
    }
    let mut swapped = false;
    for digit in 0..8 {
        let shift = digit as u32 * 8;
        let count = &mut counts[digit];
        if n == 0 || count[(items[0].key >> shift & 255) as usize] as usize == n {
            continue;
        }
        let mut sum = 0u32;
        for c in count.iter_mut() {
            let here = *c;
            *c = sum;
            sum = sum.wrapping_add(here);
        }
        if swapped {
            scatter(spare, items, shift, count);
        } else {
            scatter(items, spare, shift, count);
        }
        swapped = !swapped;
    }
    swapped
}

fn scatter(from: &[Item], to: &mut [Item], shift: u32, places: &mut [u32; 256]) {
    for item in from {
        let place = &mut places[(item.key >> shift & 255) as usize];
        to[*place as usize] = *item;
        *place = place.wrapping_add(1);
    }
}

fn merge(items: &[Item], looks: &[Look], world: &[Matrix], instances: &mut [Matrix], batches: &mut Vec<Batch>) {
    batches.clear();
    let mut last = Batch { material: 0, mesh: 0, first: 0, count: 0 };
    for (at, (item, instance)) in items.iter().zip(instances).enumerate() {
        let i = item.object as usize;
        let look = looks[i];
        if last.count == 0 || look.material != last.material || look.mesh != last.mesh {
            if last.count > 0 {
                batches.push(last);
            }
            last = Batch { material: look.material, mesh: look.mesh, first: at as u32, count: 0 };
        }
        last.count += 1;
        *instance = world[i];
    }
    if last.count > 0 {
        batches.push(last);
    }
}

fn turned(c: Camera) -> Camera {
    let x = c.ahead_x * TURN_COS - c.ahead_z * TURN_SIN;
    let z = c.ahead_x * TURN_SIN + c.ahead_z * TURN_COS;
    let long = (x * x + z * z).sqrt();
    Camera { x: c.x + x * 0.2, z: c.z + z * 0.2, ahead_x: x / long, ahead_z: z / long }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: u32 = args.get(1).map_or(40, |a| a.parse().unwrap_or(1));
    let timed = args.len() > 2;
    let mut random = Random { state: 88172645463325252 };
    let mut b = Bounds { x: vec![], y: vec![], z: vec![], radius: vec![], wide: vec![], high: vec![], deep: vec![] };
    let mut looks: Vec<Look> = vec![];
    let mut world: Vec<Matrix> = vec![];
    for _ in 0..OBJECTS {
        let x = (random.unit() * 2.0 - 1.0) * WORLD;
        let z = (random.unit() * 2.0 - 1.0) * WORLD;
        let y = (random.unit() * 2.0 - 1.0) * 40.0;
        let wide = 0.2 + random.unit() * 3.0;
        let high = 0.2 + random.unit() * 3.0;
        let deep = 0.2 + random.unit() * 3.0;
        b.x.push(x);
        b.y.push(y);
        b.z.push(z);
        b.radius.push((wide * wide + high * high + deep * deep).sqrt());
        b.wide.push(wide);
        b.high.push(high);
        b.deep.push(deep);
        let material = random.below(48);
        looks.push(Look { material: material as u16, mesh: (material * 4 + random.below(4)) as u16 });
        world.push(Matrix { cells: [wide, 0.0, 0.0, x, 0.0, high, 0.0, y, 0.0, 0.0, deep, z] });
    }
    let mut camera = Camera { x: 0.0, z: 0.0, ahead_x: 0.6, ahead_z: 0.8 };
    let mut inside = vec![0u8; OBJECTS];
    let mut visible = vec![0u32; OBJECTS];
    let mut items = vec![Item { key: 0, object: 0 }; OBJECTS];
    let mut spare = vec![Item { key: 0, object: 0 }; OBJECTS];
    let mut instances = vec![Matrix { cells: [0.0; 12] }; OBJECTS];
    let mut batches: Vec<Batch> = Vec::with_capacity(OBJECTS);
    let mut counts = [[0u32; 256]; 8];
    let (mut drawn, mut near, mut calls, mut sum) = (0u64, 0u64, 0u64, 0u64);
    let (mut total, mut worst) = (Duration::ZERO, Duration::ZERO);
    for frame in 0..frames {
        let start = Instant::now();
        camera = turned(camera);
        let planes = frustum(&camera);
        cull_spheres(&b, &planes, &mut inside);
        let candidates = gather(&inside, &mut visible);
        let count = cull_boxes(&b, &planes, &mut visible[..candidates]);
        make_keys(&b, &looks, &camera, &visible[..count], &mut items);
        let swapped = radix_sort(&mut items[..count], &mut spare, &mut counts);
        let sorted = if swapped { &spare[..count] } else { &items[..count] };
        merge(sorted, &looks, &world, &mut instances, &mut batches);
        near += candidates as u64;
        drawn += count as u64;
        calls += batches.len() as u64;
        let spent = start.elapsed();
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
        if count > 0 {
            for part in [sorted[count / 2].key, sorted[count - 1].object as u64, instances[count / 3].cells[3].to_bits() as u64] {
                sum = sum.wrapping_mul(31).wrapping_add(part);
            }
        }
    }
    let mut batched = 0u64;
    for c in &batches {
        for part in [c.material as u64, c.mesh as u64, c.first as u64, c.count as u64] {
            batched = batched.wrapping_mul(31).wrapping_add(part);
        }
    }
    println!("near {near} drawn {drawn} calls {calls}");
    println!("{sum:016x} {batched:016x}");
    if timed {
        let counted = (frames.max(2) - 1) as u128;
        eprintln!("frames {} mean {} worst {}", frames, total.as_nanos() / counted, worst.as_nanos());
    }
}
