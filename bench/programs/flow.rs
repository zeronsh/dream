use std::time::Instant;

const SIDE: usize = 256;
const CELLS: usize = SIDE * SIDE;
const GOALS: usize = 4;
const UNITS: usize = 12000;
const WALL: u8 = 255;
const FAR: u32 = u32::MAX;
const RING: usize = 64;
const NOWHERE: u8 = 8;
const BESIDE: [(i32, i32, u32); 8] = [(1, 0, 2), (-1, 0, 2), (0, 1, 2), (0, -1, 2), (1, 1, 3), (-1, 1, 3), (1, -1, 3), (-1, -1, 3)];

struct Dice(u64);
impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 24
    }
}

struct Goal {
    at: u32,
    far: Vec<u32>,
    way: Vec<u8>,
}

struct Unit {
    x: f32,
    y: f32,
    vx: f32,
    vy: f32,
    goal: u32,
}

fn spread(cost: &[u8], goal: &mut Goal, ring: &mut [Vec<u32>; RING]) {
    goal.far.fill(FAR);
    goal.far[goal.at as usize] = 0;
    ring[0].push(goal.at);
    let (mut waiting, mut now) = (1usize, 0u32);
    while waiting > 0 {
        let slot = now as usize % RING;
        let mut k = 0;
        while k < ring[slot].len() {
            let at = ring[slot][k] as usize;
            k += 1;
            if goal.far[at] != now {
                continue;
            }
            let (x, y) = ((at % SIDE) as i32, (at / SIDE) as i32);
            for (dx, dy, step) in BESIDE {
                let (p, r) = (x + dx, y + dy);
                if p < 0 || r < 0 || p >= SIDE as i32 || r >= SIDE as i32 {
                    continue;
                }
                let to = r as usize * SIDE + p as usize;
                if cost[to] == WALL {
                    continue;
                }
                if step == 3 && (cost[y as usize * SIDE + p as usize] == WALL || cost[r as usize * SIDE + x as usize] == WALL) {
                    continue;
                }
                let reached = now + step * cost[to] as u32;
                if reached < goal.far[to] {
                    goal.far[to] = reached;
                    ring[reached as usize % RING].push(to as u32);
                    waiting += 1;
                }
            }
        }
        waiting -= ring[slot].len();
        ring[slot].clear();
        now += 1;
    }
}

fn point(cost: &[u8], goal: &mut Goal) {
    for y in 0..SIDE {
        for x in 0..SIDE {
            let at = y * SIDE + x;
            let (mut best, mut way) = (goal.far[at], NOWHERE);
            if cost[at] != WALL && best != 0 {
                for (k, (dx, dy, step)) in BESIDE.iter().enumerate() {
                    let (p, r) = (x as i32 + dx, y as i32 + dy);
                    if p < 0 || r < 0 || p >= SIDE as i32 || r >= SIDE as i32 {
                        continue;
                    }
                    if *step == 3 && (cost[y * SIDE + p as usize] == WALL || cost[r as usize * SIDE + x] == WALL) {
                        continue;
                    }
                    let far = goal.far[r as usize * SIDE + p as usize];
                    if far < best {
                        (best, way) = (far, k as u8);
                    }
                }
            }
            goal.way[at] = way;
        }
    }
}

fn walk(units: &mut [Unit], goals: &[Goal], cost: &[u8], dice: &mut Dice) -> u64 {
    const SLOPE: f32 = 0.70710677;
    const WAYS: [(f32, f32); 9] = [(1.0, 0.0), (-1.0, 0.0), (0.0, 1.0), (0.0, -1.0), (SLOPE, SLOPE), (-SLOPE, SLOPE), (SLOPE, -SLOPE), (-SLOPE, -SLOPE), (0.0, 0.0)];
    let mut arrived = 0;
    for u in units {
        let at = u.y as usize % SIDE * SIDE + u.x as usize % SIDE;
        let way = goals[u.goal as usize].way[at];
        if way == NOWHERE {
            arrived += 1;
            u.goal = ((u.goal + 1) as usize % GOALS) as u32;
            if cost[at] == WALL {
                let r = dice.next();
                u.x = (r % SIDE as u64) as f32 + 0.5;
                u.y = ((r >> 8) % SIDE as u64) as f32 + 0.5;
            }
            continue;
        }
        let (wx, wy) = WAYS[(way as usize).min(8)];
        let pace = 1.5 / cost[at] as f32;
        u.vx = u.vx * 0.5 + wx * pace * 0.5;
        u.vy = u.vy * 0.5 + wy * pace * 0.5;
        let (x, y) = ((u.x + u.vx).clamp(0.0, 255.9), (u.y + u.vy).clamp(0.0, 255.9));
        if cost[y as usize % SIDE * SIDE + x as usize % SIDE] == WALL {
            u.x = (u.x as i32) as f32 + 0.5 + wx;
            u.y = (u.y as i32) as f32 + 0.5 + wy;
            (u.vx, u.vy) = (0.0, 0.0);
        } else {
            (u.x, u.y) = (x, y);
        }
    }
    arrived
}

fn mixed(sum: u64, value: u64) -> u64 {
    (sum ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ sum >> 29
}

fn free_cell(cost: &[u8], dice: &mut Dice) -> usize {
    loop {
        let at = (dice.next() % CELLS as u64) as usize;
        if cost[at] != WALL {
            return at;
        }
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(60, |a| a.parse().unwrap());
    let mut dice = Dice(3);
    let mut cost: Vec<u8> = (0..CELLS).map(|_| [1, 1, 1, 1, 2, 2, 3, 8][(dice.next() & 7) as usize]).collect();
    for _ in 0..500 {
        let r = dice.next();
        let (x, y, long) = ((r & 255) as usize, (r >> 8 & 255) as usize, 4 + (r >> 16 & 31) as usize);
        for k in 0..long {
            let at = if r >> 24 & 1 == 0 { y * SIDE + (x + k).min(255) } else { (y + k).min(255) * SIDE + x };
            cost[at] = WALL;
        }
    }
    let mut goals: Vec<Goal> = (0..GOALS).map(|_| Goal { at: free_cell(&cost, &mut dice) as u32, far: vec![FAR; CELLS], way: vec![NOWHERE; CELLS] }).collect();
    let mut units: Vec<Unit> = (0..UNITS)
        .map(|k| {
            let at = free_cell(&cost, &mut dice);
            Unit { x: (at % SIDE) as f32 + 0.5, y: (at / SIDE) as f32 + 0.5, vx: 0.0, vy: 0.0, goal: (k % GOALS) as u32 }
        })
        .collect();
    let mut ring: [Vec<u32>; RING] = std::array::from_fn(|_| vec![]);
    let (mut sum, mut arrived) = (0u64, 0u64);
    let (mut spent, mut worst, mut counted) = (0u64, 0u64, 0u64);
    for f in 0..frames {
        let start = Instant::now();
        for _ in 0..12 {
            let at = (dice.next() % CELLS as u64) as usize;
            cost[at] = if cost[at] == WALL { 1 } else { WALL };
        }
        let g = f % GOALS;
        if f / GOALS % 4 == 3 || cost[goals[g].at as usize] == WALL {
            goals[g].at = free_cell(&cost, &mut dice) as u32;
        }
        for goal in &mut goals[g / 2 * 2..g / 2 * 2 + 2] {
            spread(&cost, goal, &mut ring);
            point(&cost, goal);
        }
        arrived += walk(&mut units, &goals, &cost, &mut dice);
        for k in 0..64 {
            let u = &units[(f * 64 + k) % UNITS];
            sum = mixed(sum, ((u.x * 4096.0) as u64) << 32 | (u.y * 4096.0) as u64);
        }
        sum = mixed(sum, goals[g].far[(dice.next() % CELLS as u64) as usize] as u64);
        let nanos = start.elapsed().as_nanos() as u64;
        if f > 0 || frames == 1 {
            spent += nanos;
            worst = worst.max(nanos);
            counted += 1;
        }
    }
    println!("{arrived} arrived {sum:016x}");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", spent / counted.max(1));
    }
}
