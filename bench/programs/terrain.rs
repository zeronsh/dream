use std::time::Instant;

const SIDE: usize = 256;
const CHUNK: usize = 32;
const WIDE: usize = CHUNK + 2;
const AIR: u8 = 0;
const STONE: u8 = 1;
const DIRT: u8 = 2;
const GRASS: u8 = 3;
const SLOPES: [[f32; 3]; 12] = [
    [1.0, 1.0, 0.0],
    [-1.0, 1.0, 0.0],
    [1.0, -1.0, 0.0],
    [-1.0, -1.0, 0.0],
    [1.0, 0.0, 1.0],
    [-1.0, 0.0, 1.0],
    [1.0, 0.0, -1.0],
    [-1.0, 0.0, -1.0],
    [0.0, 1.0, 1.0],
    [0.0, -1.0, 1.0],
    [0.0, 1.0, -1.0],
    [0.0, -1.0, -1.0],
];

struct Terrain {
    heights: Vec<f32>,
    east: Vec<f32>,
    up: Vec<f32>,
    south: Vec<f32>,
    order: [u8; 512],
    blocks: Vec<u8>,
    quads: Vec<u64>,
}

#[inline]
fn stir(x: u32, y: u32) -> u32 {
    let h = (x.wrapping_mul(0x1f123bb5) ^ y.wrapping_mul(0x5f356495)).wrapping_mul(0x27d4eb2d);
    h ^ h >> 15
}

#[inline]
fn slope(h: u32, x: f32, y: f32) -> f32 {
    let (u, v) = if h & 4 == 0 { (x, y) } else { (y, x) };
    (if h & 1 == 0 { u } else { -u }) + (if h & 2 == 0 { 2.0 * v } else { -2.0 * v })
}

#[inline]
fn fade(t: f32) -> f32 {
    t * t * t * (t * (t * 6.0 - 15.0) + 10.0)
}

#[inline]
fn mixed(a: f32, b: f32, t: f32) -> f32 {
    a + t * (b - a)
}

fn add_noise(row: &mut [f32], x: f32, y: f32, scale: f32, strength: f32) {
    let y = y * scale;
    let low = y.floor();
    let (iy, fy) = (low as i32 as u32, y - low);
    let v = fade(fy);
    for (i, out) in row.iter_mut().enumerate() {
        let x = (x + i as i32 as f32) * scale;
        let left = x.floor();
        let (ix, fx) = (left as i32 as u32, x - left);
        let u = fade(fx);
        let a = slope(stir(ix, iy), fx, fy);
        let b = slope(stir(ix.wrapping_add(1), iy), fx - 1.0, fy);
        let c = slope(stir(ix, iy.wrapping_add(1)), fx, fy - 1.0);
        let d = slope(stir(ix.wrapping_add(1), iy.wrapping_add(1)), fx - 1.0, fy - 1.0);
        *out += strength * mixed(mixed(a, b, u), mixed(c, d, u), v);
    }
}

#[inline]
fn corner(h: u8, x: f32, y: f32, z: f32) -> f32 {
    let t = 0.6 - x * x - y * y - z * z;
    if t < 0.0 {
        return 0.0;
    }
    let [a, b, c] = SLOPES[(h % 12) as usize];
    let t2 = t * t;
    t2 * t2 * (a * x + b * y + c * z)
}

fn simplex(order: &[u8; 512], x: f32, y: f32, z: f32) -> f32 {
    const THIRD: f32 = 0.33333334;
    const SIXTH: f32 = 0.16666667;
    let s = (x + y + z) * THIRD;
    let (i, j, k) = ((x + s).floor(), (y + s).floor(), (z + s).floor());
    let t = (i + j + k) * SIXTH;
    let (x0, y0, z0) = (x - (i - t), y - (j - t), z - (k - t));
    let (i1, j1, k1, i2, j2, k2) = if x0 >= y0 {
        if y0 >= z0 {
            (1usize, 0usize, 0usize, 1usize, 1usize, 0usize)
        } else if x0 >= z0 {
            (1, 0, 0, 1, 0, 1)
        } else {
            (0, 0, 1, 1, 0, 1)
        }
    } else if y0 < z0 {
        (0, 0, 1, 0, 1, 1)
    } else if x0 < z0 {
        (0, 1, 0, 0, 1, 1)
    } else {
        (0, 1, 0, 1, 1, 0)
    };
    let (x1, y1, z1) = (x0 - i1 as i32 as f32 + SIXTH, y0 - j1 as i32 as f32 + SIXTH, z0 - k1 as i32 as f32 + SIXTH);
    let (x2, y2, z2) = (x0 - i2 as i32 as f32 + THIRD, y0 - j2 as i32 as f32 + THIRD, z0 - k2 as i32 as f32 + THIRD);
    let (x3, y3, z3) = (x0 - 0.5, y0 - 0.5, z0 - 0.5);
    let ii = (i as i32 & 255) as usize;
    let jj = (j as i32 & 255) as usize;
    let kk = (k as i32 & 255) as usize;
    let at = |a: usize, b: usize, c: usize| order[ii + a + order[jj + b + order[kk + c] as usize] as usize];
    let sum = corner(at(0, 0, 0), x0, y0, z0)
        + corner(at(i1, j1, k1), x1, y1, z1)
        + corner(at(i2, j2, k2), x2, y2, z2)
        + corner(at(1, 1, 1), x3, y3, z3);
    32.0 * sum
}

impl Terrain {
    fn new() -> Terrain {
        let mut order = [0u8; 512];
        for i in 0..256 {
            order[i] = i as u8;
        }
        let mut state = 99u64;
        for i in 0..255 {
            state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            let other = (state >> 33) as usize % (256 - i);
            order.swap(255 - i, other);
        }
        order.copy_within(0..256, 256);
        Terrain {
            heights: vec![0.0; SIDE * SIDE],
            east: vec![0.0; SIDE * SIDE],
            up: vec![0.0; SIDE * SIDE],
            south: vec![0.0; SIDE * SIDE],
            order,
            blocks: vec![AIR; WIDE * WIDE * WIDE],
            quads: Vec::with_capacity(CHUNK * CHUNK * CHUNK * 3),
        }
    }

    fn raise(&mut self, x: f32, y: f32) {
        self.heights.fill(0.0);
        for (r, row) in self.heights.chunks_exact_mut(SIDE).enumerate() {
            let (mut scale, mut strength) = (0.0078125f32, 24.0f32);
            for _ in 0..6 {
                add_noise(row, x, y + r as i32 as f32, scale, strength);
                scale *= 2.0;
                strength *= 0.5;
            }
        }
    }

    fn light(&mut self) {
        for r in 1..SIDE - 1 {
            let above = &self.heights[(r - 1) * SIDE..r * SIDE];
            let row = &self.heights[r * SIDE..(r + 1) * SIDE];
            let below = &self.heights[(r + 1) * SIDE..(r + 2) * SIDE];
            let east = &mut self.east[r * SIDE..(r + 1) * SIDE];
            let up = &mut self.up[r * SIDE..(r + 1) * SIDE];
            let south = &mut self.south[r * SIDE..(r + 1) * SIDE];
            for i in 1..SIDE - 1 {
                let dx = row[i - 1] - row[i + 1];
                let dz = above[i] - below[i];
                let size = 1.0 / (dx * dx + 4.0 + dz * dz).sqrt();
                east[i] = dx * size;
                up[i] = 2.0 * size;
                south[i] = dz * size;
            }
        }
    }

    fn carve(&mut self, x: f32, y: f32) {
        for bz in 0..WIDE {
            for by in 0..WIDE {
                let ground = self.heights[bz * SIDE + by];
                let row = &mut self.blocks[(bz * WIDE + by) * WIDE..(bz * WIDE + by + 1) * WIDE];
                for (i, out) in row.iter_mut().enumerate() {
                    let (px, py, pz) = (i as i32 as f32, by as i32 as f32 + x, bz as i32 as f32 + y);
                    let bumps = 8.0 * simplex(&self.order, px * 0.05, py * 0.05, pz * 0.05)
                        + 4.0 * simplex(&self.order, px * 0.1, py * 0.1, pz * 0.1);
                    let depth = ground + 16.0 - px + bumps;
                    *out = if depth <= 0.0 {
                        AIR
                    } else if depth < 1.0 {
                        GRASS
                    } else if depth < 4.0 {
                        DIRT
                    } else {
                        STONE
                    };
                }
            }
        }
    }

    fn mesh(&mut self) {
        const STRIDES: [usize; 3] = [1, WIDE, WIDE * WIDE];
        self.quads.clear();
        let mut mask = [AIR; CHUNK * CHUNK];
        for axis in 0..3 {
            let (deep, across, down) = (STRIDES[axis], STRIDES[(axis + 1) % 3], STRIDES[(axis + 2) % 3]);
            for side in 0..2 {
                for slice in 1..CHUNK + 1 {
                    for (b, row) in mask.chunks_exact_mut(CHUNK).enumerate() {
                        let start = slice * deep + across + (b + 1) * down;
                        let next = if side == 0 { start + deep } else { start - deep };
                        for (a, out) in row.iter_mut().enumerate() {
                            let covered = self.blocks[next + a * across] != AIR;
                            *out = if covered { AIR } else { self.blocks[start + a * across] };
                        }
                    }
                    self.merge(&mut mask, ((axis * 2 + side) as u64) << 32 | (slice as u64) << 24);
                }
            }
        }
    }

    fn merge(&mut self, mask: &mut [u8; CHUNK * CHUNK], place: u64) {
        for b in 0..CHUNK {
            let mut a = 0;
            while a < CHUNK {
                let kind = mask[b * CHUNK + a];
                if kind == AIR {
                    a += 1;
                    continue;
                }
                let mut width = 1;
                while a + width < CHUNK && mask[b * CHUNK + a + width] == kind {
                    width += 1;
                }
                let mut height = 1;
                while b + height < CHUNK {
                    let row = &mask[(b + height) * CHUNK + a..(b + height) * CHUNK + a + width];
                    if !row.iter().all(|&k| k == kind) {
                        break;
                    }
                    height += 1;
                }
                for r in b..b + height {
                    mask[r * CHUNK + a..r * CHUNK + a + width].fill(AIR);
                }
                self.quads.push(
                    place | (kind as u64) << 40 | a as u64 | (b as u64) << 6 | (width as u64) << 12 | (height as u64) << 18,
                );
                a += width;
            }
        }
    }

    fn frame(&mut self, number: usize) {
        let (x, y) = (number as i32 as f32 * 7.0 - 100.0, number as i32 as f32 * 3.0 - 50.0);
        self.raise(x, y);
        self.light();
        self.carve(x, y);
        self.mesh();
    }
}

fn digest(xs: &[f32]) -> u32 {
    xs.iter().enumerate().fold(0u32, |sum, (i, x)| sum.wrapping_add(x.to_bits().wrapping_mul(i as u32 | 1)))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(8, |a| a.parse().unwrap_or(0));
    let mut terrain = Terrain::new();
    let (mut total, mut worst) = (0u64, 0u64);
    let (mut count, mut sum) = (0u64, 0u64);
    for frame in 0..frames {
        let before = Instant::now();
        terrain.frame(frame);
        count += terrain.quads.len() as u64;
        for q in &terrain.quads {
            sum = (sum ^ q).wrapping_mul(0x100000001b3);
        }
        let spent = before.elapsed().as_nanos() as u64;
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    let normals = digest(&terrain.east) ^ digest(&terrain.up) ^ digest(&terrain.south);
    println!("{} {} {} {}", count, sum, digest(&terrain.heights), normals);
    if args.len() > 2 {
        eprintln!("frames {} mean {} worst {}", frames, total / (frames as u64).saturating_sub(1).max(1), worst);
    }
}
