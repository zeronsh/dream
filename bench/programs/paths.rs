use std::time::Instant;

const SIDE: usize = 1024;
const CELLS: usize = SIDE * SIDE;
const AGENTS: usize = 64;
const REACH: usize = 56;
const LIMIT: usize = 6000;
const STEPS: [i32; 8] = [1, -1, 1024, -1024, 1025, 1023, -1023, -1025];
const LENGTHS: [u32; 8] = [10, 10, 10, 10, 14, 14, 14, 14];

struct Dice(u64);

impl Dice {
    fn next(&mut self, below: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % below
    }
}

struct Heap {
    keys: Vec<u64>,
}

impl Heap {
    #[inline]
    fn push(&mut self, key: u64) {
        self.keys.push(key);
        let keys = &mut self.keys[..];
        let mut i = keys.len() - 1;
        while i > 0 {
            let up = (i - 1) / 2;
            if keys[up] <= key {
                break;
            }
            keys[i] = keys[up];
            i = up;
        }
        keys[i] = key;
    }

    #[inline]
    fn pop(&mut self) -> Option<u64> {
        let last = self.keys.pop()?;
        let keys = &mut self.keys[..];
        if keys.is_empty() {
            return Some(last);
        }
        let first = keys[0];
        let mut i = 0;
        loop {
            let mut child = 2 * i + 1;
            if child >= keys.len() {
                break;
            }
            if child + 1 < keys.len() && keys[child + 1] < keys[child] {
                child += 1;
            }
            if keys[child] >= last {
                break;
            }
            keys[i] = keys[child];
            i = child;
        }
        keys[i] = last;
        Some(first)
    }
}

#[derive(Clone, Copy)]
struct Place {
    spent: u32,
    mark: u32,
}

#[derive(Clone, Copy)]
struct Agent {
    at: u32,
    goal: u32,
}

struct World {
    costs: Vec<u8>,
    places: Vec<Place>,
    came: Vec<u8>,
    open: Heap,
    path: Vec<u32>,
    agents: Vec<Agent>,
    dice: Dice,
    generation: u32,
    opened: u64,
    walked: u64,
    spent: u64,
    lost: u64,
}

#[inline]
fn far(at: u32, goal: u32) -> u32 {
    let side = SIDE as u32;
    let dx = (at % side).abs_diff(goal % side);
    let dy = (at / side).abs_diff(goal / side);
    10 * dx.max(dy) + 4 * dx.min(dy)
}

impl World {
    fn new() -> World {
        let mut w = World {
            costs: vec![0; CELLS],
            places: vec![Place { spent: 0, mark: 0 }; CELLS],
            came: vec![0; CELLS],
            open: Heap { keys: Vec::with_capacity(1 << 18) },
            path: Vec::with_capacity(1 << 16),
            agents: Vec::new(),
            dice: Dice(17),
            generation: 0,
            opened: 0,
            walked: 0,
            spent: 0,
            lost: 0,
        };
        let coarse: Vec<u8> = (0..CELLS / 64).map(|_| w.dice.next(4) as u8 + 1).collect();
        for y in 1..SIDE - 1 {
            for x in 1..SIDE - 1 {
                w.costs[y * SIDE + x] = coarse[y / 8 * (SIDE / 8) + x / 8];
            }
        }
        for _ in 0..9000 {
            let step = if w.dice.next(2) == 0 { 1 } else { SIDE };
            let mut at = w.dice.next(CELLS);
            for _ in 0..w.dice.next(36) + 4 {
                if at < CELLS {
                    w.costs[at] = 0;
                }
                at += step;
            }
        }
        for _ in 0..AGENTS {
            let at = w.free_near(SIDE / 2, SIDE / 2, SIDE / 2 - 1);
            w.agents.push(Agent { at, goal: at });
        }
        w
    }

    fn free_near(&mut self, x: usize, y: usize, reach: usize) -> u32 {
        loop {
            let nx = x + self.dice.next(2 * reach);
            let ny = y + self.dice.next(2 * reach);
            if nx < reach || ny < reach {
                continue;
            }
            let (cx, cy) = (nx - reach, ny - reach);
            if cx < SIDE && cy < SIDE && self.costs[cy * SIDE + cx] != 0 {
                return (cy * SIDE + cx) as u32;
            }
        }
    }

    fn search(&mut self, start: u32, goal: u32) -> bool {
        self.generation += 2;
        let seen = self.generation;
        let done = seen + 1;
        let costs = &self.costs[..];
        let places = &mut self.places[..];
        let came = &mut self.came[..];
        let open = &mut self.open;
        open.keys.clear();
        places[start as usize] = Place { spent: 0, mark: seen };
        open.push((far(start, goal) as u64) << 32 | start as u64);
        let mut count = 0;
        while let Some(key) = open.pop() {
            let at = key as u32;
            if at == goal {
                self.opened += count as u64;
                return true;
            }
            let place = &mut places[at as usize];
            if place.mark == done {
                continue;
            }
            place.mark = done;
            count += 1;
            if count > LIMIT {
                break;
            }
            let spent = place.spent;
            for way in 0..8 {
                let next = at.wrapping_add(STEPS[way] as u32);
                let cost = costs[next as usize];
                if cost == 0 {
                    continue;
                }
                let there = &mut places[next as usize];
                if there.mark == done {
                    continue;
                }
                let through = spent + cost as u32 * LENGTHS[way];
                if there.mark == seen && there.spent <= through {
                    continue;
                }
                *there = Place { spent: through, mark: seen };
                came[next as usize] = way as u8;
                open.push(((through + far(next, goal)) as u64) << 32 | next as u64);
            }
        }
        self.opened += count as u64;
        false
    }

    fn frame(&mut self) {
        for i in 0..self.agents.len() {
            let Agent { mut at, mut goal } = self.agents[i];
            if at == goal {
                goal = self.free_near(at as usize % SIDE, at as usize / SIDE, REACH);
            }
            if self.search(at, goal) {
                self.spent += self.places[goal as usize].spent as u64;
                self.path.clear();
                let mut back = goal;
                while back != at {
                    self.path.push(back);
                    back = back.wrapping_sub(STEPS[self.came[back as usize] as usize] as u32);
                }
                let len = self.path.len();
                self.walked += len as u64;
                at = if len > 6 { self.path[len - 6] } else { goal };
            } else {
                self.lost += 1;
                goal = at;
            }
            self.agents[i] = Agent { at, goal };
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(12, |a| a.parse().unwrap_or(0));
    let mut world = World::new();
    let (mut total, mut worst) = (0u64, 0u64);
    for frame in 0..frames {
        let before = Instant::now();
        world.frame();
        let spent = before.elapsed().as_nanos() as u64;
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    println!("{} {} {} {}", world.opened, world.walked, world.spent, world.lost);
    if args.len() > 2 {
        eprintln!("frames {} mean {} worst {}", frames, total / (frames as u64).saturating_sub(1).max(1), worst);
    }
}
