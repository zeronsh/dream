use std::time::Instant;

const SIDE: usize = 32;
const ACROSS: usize = 8;
const LAYERS: usize = 3;
const CHUNKS: usize = ACROSS * ACROSS * LAYERS;
const WIDE: usize = ACROSS * SIDE;
const TALL: usize = LAYERS * SIDE;
const DIGS: usize = 5;
const KINDS: usize = 6;

struct Dice(u64);
impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 24
    }
}

struct Chunk {
    blocks: Box<[u8; SIDE * SIDE * SIDE]>,
    faces: Vec<u64>,
    is_stale: bool,
}

struct World {
    chunks: Vec<Chunk>,
}

fn chunk_at(x: usize, y: usize, z: usize) -> usize {
    (y / SIDE * ACROSS + z / SIDE) * ACROSS + x / SIDE
}
fn block_at(x: usize, y: usize, z: usize) -> usize {
    (y % SIDE * SIDE + z % SIDE) * SIDE + x % SIDE
}
fn inside(x: i32, y: i32, z: i32) -> bool {
    x >= 0 && y >= 0 && z >= 0 && x < WIDE as i32 && y < TALL as i32 && z < WIDE as i32
}

impl World {
    fn get(&self, x: i32, y: i32, z: i32) -> u8 {
        if !inside(x, y, z) {
            return 0;
        }
        let (x, y, z) = (x as usize, y as usize, z as usize);
        self.chunks[chunk_at(x, y, z)].blocks[block_at(x, y, z)]
    }
    fn set(&mut self, x: i32, y: i32, z: i32, kind: u8) {
        if !inside(x, y, z) {
            return;
        }
        let (a, b, c) = (x as usize, y as usize, z as usize);
        let chunk = &mut self.chunks[chunk_at(a, b, c)];
        let at = block_at(a, b, c);
        if chunk.blocks[at] == kind {
            return;
        }
        chunk.blocks[at] = kind;
        chunk.is_stale = true;
        for (dx, dy, dz) in [(1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)] {
            let (p, q, r) = (x + dx, y + dy, z + dz);
            if inside(p, q, r) {
                self.chunks[chunk_at(p as usize, q as usize, r as usize)].is_stale = true;
            }
        }
    }
}

struct Columns {
    solid: [[u64; 34 * 34]; 3],
    rows: [[u32; SIDE]; SIDE * KINDS],
    used: [u32; KINDS],
}

fn gather(world: &World, at: usize, c: &mut Columns) {
    let (left, back, low) = ((at % ACROSS * SIDE) as i32, (at / ACROSS % ACROSS * SIDE) as i32, (at / (ACROSS * ACROSS) * SIDE) as i32);
    for plane in &mut c.solid {
        plane.fill(0);
    }
    let blocks = &world.chunks[at].blocks;
    for y in 0..SIDE {
        for z in 0..SIDE {
            for x in 0..SIDE {
                let full = (blocks[(y * SIDE + z) * SIDE + x] != 0) as u64;
                c.solid[0][(y + 1) * 34 + z + 1] |= full << (x + 1);
                c.solid[1][(z + 1) * 34 + x + 1] |= full << (y + 1);
                c.solid[2][(y + 1) * 34 + x + 1] |= full << (z + 1);
            }
        }
    }
    let full = |x: i32, y: i32, z: i32| (world.get(left + x, low + y, back + z) != 0) as u64;
    for a in 0..SIDE {
        for b in 0..SIDE {
            let (i, j, k) = (a as i32, b as i32, (a + 1) * 34 + b + 1);
            c.solid[0][k] |= full(-1, i, j) | full(32, i, j) << 33;
            c.solid[1][k] |= full(j, -1, i) | full(j, 32, i) << 33;
            c.solid[2][k] |= full(j, i, -1) | full(j, i, 32) << 33;
        }
    }
}

fn kind_at(blocks: &[u8; SIDE * SIDE * SIDE], axis: usize, a: usize, b: usize, depth: usize) -> usize {
    let at = match axis {
        0 => (a * SIDE + b) * SIDE + depth,
        1 => (depth * SIDE + a) * SIDE + b,
        _ => (a * SIDE + depth) * SIDE + b,
    };
    blocks[at & 32767] as usize
}

fn mesh(chunk: &mut Chunk, c: &mut Columns) {
    chunk.faces.clear();
    for side in 0..6 {
        let axis = side / 2;
        c.used.fill(0);
        for a in 0..SIDE {
            for b in 0..SIDE {
                let solid = c.solid[axis][(a + 1) * 34 + b + 1];
                let seen = if side % 2 == 0 { solid & !(solid << 1) } else { solid & !(solid >> 1) };
                let mut bits = (seen >> 1) as u32;
                while bits != 0 {
                    let depth = bits.trailing_zeros() as usize;
                    bits &= bits - 1;
                    let kind = kind_at(&chunk.blocks, axis, a, b, depth);
                    c.rows[kind * SIDE + depth][a] |= 1 << b;
                    c.used[kind] |= 1 << depth;
                }
            }
        }
        for kind in 1..KINDS {
            let mut layers = c.used[kind];
            while layers != 0 {
                let depth = layers.trailing_zeros() as usize;
                layers &= layers - 1;
                let rows = &mut c.rows[kind * SIDE + depth];
                for a in 0..SIDE {
                    let mut row = rows[a];
                    while row != 0 {
                        let from = row.trailing_zeros();
                        let wide = (!(row >> from)).trailing_zeros();
                        let mask = (if wide >= 32 { u32::MAX } else { (1 << wide) - 1 }) << from;
                        row &= !mask;
                        let mut high = 1;
                        while a + high < SIDE && rows[a + high] & mask == mask {
                            rows[a + high] &= !mask;
                            high += 1;
                        }
                        chunk.faces.push(from as u64 | (a as u64) << 6 | (depth as u64) << 12 | (wide as u64) << 18 | (high as u64) << 24 | (side as u64) << 30 | (kind as u64) << 33);
                    }
                    rows[a] = 0;
                }
            }
        }
    }
    chunk.is_stale = false;
}

fn mixed(sum: u64, value: u64) -> u64 {
    (sum ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ sum >> 29
}

fn height(x: usize, z: usize) -> usize {
    let wave = |v: usize, period: usize, high: usize| {
        let at = v % (2 * period);
        (if at < period { at } else { 2 * period - at }) * high / period
    };
    20 + wave(x, 37, 14) + wave(z, 53, 18) + wave(x + z, 23, 7) + wave(x + 3 * z, 71, 9)
}

fn made() -> World {
    let chunks = (0..CHUNKS).map(|at| {
        let mut chunk = Chunk { blocks: Box::new([0; SIDE * SIDE * SIDE]), faces: vec![], is_stale: true };
        let (left, back, low) = (at % ACROSS * SIDE, at / ACROSS % ACROSS * SIDE, at / (ACROSS * ACROSS) * SIDE);
        for z in 0..SIDE {
            for x in 0..SIDE {
                let top = height(left + x, back + z);
                for y in 0..SIDE {
                    let h = low + y;
                    if h >= top {
                        continue;
                    }
                    chunk.blocks[(y * SIDE + z) * SIDE + x] = if h + 1 == top {
                        3
                    } else if h + 4 > top {
                        2
                    } else if (left + x) / 5 + (back + z) / 7 + h / 3 & 15 == 0 {
                        4
                    } else {
                        1
                    };
                }
            }
        }
        chunk
    });
    World { chunks: chunks.collect() }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(40, |a| a.parse().unwrap());
    let mut world = made();
    let mut dice = Dice(9);
    let mut columns = Box::new(Columns { solid: [[0; 34 * 34]; 3], rows: [[0; SIDE]; SIDE * KINDS], used: [0; KINDS] });
    let (mut sum, mut meshed, mut faces) = (0u64, 0u64, 0u64);
    let (mut spent, mut worst, mut counted) = (0u64, 0u64, 0u64);
    for f in 0..frames {
        let start = Instant::now();
        for _ in 0..DIGS {
            let r = dice.next();
            let (x, z) = ((r % WIDE as u64) as i32, ((r >> 8) % WIDE as u64) as i32);
            let y = height(x as usize, z as usize) as i32 - (r >> 16 & 7) as i32;
            let (reach, kind) = (3 + (r >> 20 & 3) as i32, if r >> 24 & 3 == 0 { 5 } else { 0 });
            for dy in -reach..=reach {
                for dz in -reach..=reach {
                    for dx in -reach..=reach {
                        if dx * dx + dy * dy + dz * dz <= reach * reach {
                            world.set(x + dx, y + dy, z + dz, kind);
                        }
                    }
                }
            }
        }
        for at in 0..CHUNKS {
            if world.chunks[at].is_stale {
                gather(&world, at, &mut columns);
                mesh(&mut world.chunks[at], &mut columns);
                meshed += 1;
                for face in &world.chunks[at].faces {
                    sum = mixed(sum, *face);
                }
                faces += world.chunks[at].faces.len() as u64;
            }
        }
        let nanos = start.elapsed().as_nanos() as u64;
        if f > 0 || frames == 1 {
            spent += nanos;
            worst = worst.max(nanos);
            counted += 1;
        }
    }
    println!("{meshed} chunks {faces} faces {sum:016x}");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", spent / counted.max(1));
    }
}
