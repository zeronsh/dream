use std::time::{Duration, Instant};

const UNITS: usize = 60000;
const TURRETS: usize = 10000;
const SHOTS: usize = 60000;
const SLOTS: usize = UNITS + TURRETS + SHOTS;
const WORLD: f32 = 1000.0;
const STEP: f32 = 0.0166666675;
const PULL: f32 = 0.5;
const DRAG: f32 = 0.995;
const FULL: f32 = 100.0;
const HEALING: f32 = 0.05;
const DAMAGE: f32 = 40.0;
const SPEED: f32 = 240.0;
const LIFE: f32 = 0.5;

const UNIT: u32 = 0;
const TURRET: u32 = 1;
const SHOT: u32 = 2;

#[derive(Clone, Copy)]
struct Handle {
    slot: u32,
    generation: u32,
}

#[derive(Clone, Copy)]
struct Place {
    generation: u32,
    at: u32,
}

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
    fn below(&mut self, limit: usize) -> usize {
        ((self.next() as u64).wrapping_mul(limit as u64) >> 32) as usize
    }
    fn unit(&mut self) -> f32 {
        (self.next() >> 8) as f32 * 0.000000059604645
    }
}

struct Registry {
    places: Vec<Place>,
    free: Vec<u32>,
}

impl Registry {
    fn create(&mut self, kind: u32, row: usize) -> Handle {
        let slot = self.free.pop().expect("no slot is left");
        let place = &mut self.places[slot as usize];
        place.at = (row as u32) << 2 | kind;
        Handle { slot, generation: place.generation }
    }
    fn destroy(&mut self, handle: Handle) {
        let place = &mut self.places[handle.slot as usize];
        place.generation = place.generation.wrapping_add(1);
        self.free.push(handle.slot);
    }
    fn move_to(&mut self, handle: Handle, kind: u32, row: usize) {
        self.places[handle.slot as usize].at = (row as u32) << 2 | kind;
    }
    fn find(&self, handle: Handle) -> Option<u32> {
        let place = self.places[handle.slot as usize];
        (place.generation == handle.generation).then_some(place.at)
    }
}

struct Units {
    x: Vec<f32>,
    y: Vec<f32>,
    vx: Vec<f32>,
    vy: Vec<f32>,
    health: Vec<f32>,
    timer: Vec<f32>,
    target: Vec<Handle>,
    me: Vec<Handle>,
}

struct Turrets {
    x: Vec<f32>,
    y: Vec<f32>,
    health: Vec<f32>,
    timer: Vec<f32>,
    target: Vec<Handle>,
    me: Vec<Handle>,
}

struct Shots {
    x: Vec<f32>,
    y: Vec<f32>,
    vx: Vec<f32>,
    vy: Vec<f32>,
    life: Vec<f32>,
    target: Vec<Handle>,
    me: Vec<Handle>,
}

struct World {
    registry: Registry,
    units: Units,
    turrets: Turrets,
    shots: Shots,
    random: Random,
    dead: Vec<Handle>,
    spawned: u64,
    removed: u64,
    hits: u64,
}

fn position(registry: &Registry, units: &Units, turrets: &Turrets, handle: Handle) -> Option<(f32, f32)> {
    let at = registry.find(handle)?;
    let row = (at >> 2) as usize;
    Some(if at & 3 == UNIT { (units.x[row], units.y[row]) } else { (turrets.x[row], turrets.y[row]) })
}

fn stale(me: Handle) -> Handle {
    Handle { slot: me.slot, generation: me.generation.wrapping_sub(1) }
}

impl World {
    fn new() -> World {
        World {
            registry: Registry {
                places: vec![Place { generation: 0, at: 0 }; SLOTS],
                free: (0..SLOTS as u32).rev().collect(),
            },
            units: Units {
                x: Vec::with_capacity(UNITS),
                y: Vec::with_capacity(UNITS),
                vx: Vec::with_capacity(UNITS),
                vy: Vec::with_capacity(UNITS),
                health: Vec::with_capacity(UNITS),
                timer: Vec::with_capacity(UNITS),
                target: Vec::with_capacity(UNITS),
                me: Vec::with_capacity(UNITS),
            },
            turrets: Turrets {
                x: Vec::with_capacity(TURRETS),
                y: Vec::with_capacity(TURRETS),
                health: Vec::with_capacity(TURRETS),
                timer: Vec::with_capacity(TURRETS),
                target: Vec::with_capacity(TURRETS),
                me: Vec::with_capacity(TURRETS),
            },
            shots: Shots {
                x: Vec::with_capacity(SHOTS),
                y: Vec::with_capacity(SHOTS),
                vx: Vec::with_capacity(SHOTS),
                vy: Vec::with_capacity(SHOTS),
                life: Vec::with_capacity(SHOTS),
                target: Vec::with_capacity(SHOTS),
                me: Vec::with_capacity(SHOTS),
            },
            random: Random { state: 88172645463325252 },
            dead: Vec::with_capacity(SHOTS),
            spawned: 0,
            removed: 0,
            hits: 0,
        }
    }
    fn add_unit(&mut self) {
        let me = self.registry.create(UNIT, self.units.me.len());
        self.units.x.push(self.random.unit() * WORLD);
        self.units.y.push(self.random.unit() * WORLD);
        self.units.vx.push(self.random.unit() * 40.0 - 20.0);
        self.units.vy.push(self.random.unit() * 40.0 - 20.0);
        self.units.health.push(FULL);
        self.units.timer.push(self.random.unit());
        self.units.target.push(stale(me));
        self.units.me.push(me);
        self.spawned += 1;
    }
    fn add_turret(&mut self) {
        let me = self.registry.create(TURRET, self.turrets.me.len());
        self.turrets.x.push(self.random.unit() * WORLD);
        self.turrets.y.push(self.random.unit() * WORLD);
        self.turrets.health.push(FULL);
        self.turrets.timer.push(self.random.unit());
        self.turrets.target.push(stale(me));
        self.turrets.me.push(me);
        self.spawned += 1;
    }
    fn add_shot(&mut self, x: f32, y: f32, target: Handle) {
        if self.shots.me.len() == SHOTS {
            return;
        }
        let me = self.registry.create(SHOT, self.shots.me.len());
        self.shots.x.push(x);
        self.shots.y.push(y);
        self.shots.vx.push(0.0);
        self.shots.vy.push(0.0);
        self.shots.life.push(LIFE);
        self.shots.target.push(target);
        self.shots.me.push(me);
        self.spawned += 1;
    }
    fn any_target(&mut self) -> Handle {
        let units = self.units.me.len();
        let pick = self.random.below(units + self.turrets.me.len());
        if pick < units { self.units.me[pick] } else { self.turrets.me[pick - units] }
    }
    fn steer(&mut self) {
        for i in 0..self.units.me.len() {
            if let Some((x, y)) = position(&self.registry, &self.units, &self.turrets, self.units.target[i]) {
                let dx = x - self.units.x[i];
                let dy = y - self.units.y[i];
                let pull = PULL / (dx * dx + dy * dy + 1.0).sqrt();
                self.units.vx[i] = (self.units.vx[i] + dx * pull) * DRAG;
                self.units.vy[i] = (self.units.vy[i] + dy * pull) * DRAG;
            } else {
                self.units.target[i] = self.any_target();
            }
        }
    }
    fn units_fire(&mut self) {
        for i in 0..self.units.me.len() {
            self.units.timer[i] -= STEP;
            if self.units.timer[i] <= 0.0 {
                self.units.timer[i] += 0.5 + self.random.unit();
                self.add_shot(self.units.x[i], self.units.y[i], self.units.target[i]);
            }
        }
    }
    fn turrets_fire(&mut self) {
        for i in 0..self.turrets.me.len() {
            self.turrets.timer[i] -= STEP;
            if self.turrets.timer[i] <= 0.0 {
                self.turrets.timer[i] += 1.0 + self.random.unit();
                self.turrets.target[i] = self.any_target();
                self.add_shot(self.turrets.x[i], self.turrets.y[i], self.turrets.target[i]);
            }
        }
    }
    fn guide(&mut self) {
        for i in 0..self.shots.me.len() {
            let target = self.shots.target[i];
            if let Some((x, y)) = position(&self.registry, &self.units, &self.turrets, target) {
                let dx = x - self.shots.x[i];
                let dy = y - self.shots.y[i];
                let square = dx * dx + dy * dy;
                let speed = SPEED / (square + 0.01).sqrt();
                self.shots.vx[i] = dx * speed;
                self.shots.vy[i] = dy * speed;
                if square < 25.0 {
                    self.shots.life[i] = 0.0;
                    self.hits += 1;
                    self.hurt(target);
                }
            }
        }
    }
    fn hurt(&mut self, target: Handle) {
        let Some(at) = self.registry.find(target) else { return };
        let row = (at >> 2) as usize;
        let health = if at & 3 == UNIT { &mut self.units.health[row] } else { &mut self.turrets.health[row] };
        let before = *health;
        *health -= DAMAGE;
        if before > 0.0 && *health <= 0.0 {
            self.dead.push(target);
        }
    }
    fn end_shots(&mut self) {
        let mut i = 0;
        while i < self.shots.me.len() {
            if self.shots.life[i] > 0.0 {
                i += 1;
                continue;
            }
            self.shots.x.swap_remove(i);
            self.shots.y.swap_remove(i);
            self.shots.vx.swap_remove(i);
            self.shots.vy.swap_remove(i);
            self.shots.life.swap_remove(i);
            self.shots.target.swap_remove(i);
            let me = self.shots.me.swap_remove(i);
            if i < self.shots.me.len() {
                self.registry.move_to(self.shots.me[i], SHOT, i);
            }
            self.registry.destroy(me);
            self.removed += 1;
        }
    }
    fn bury(&mut self) {
        while let Some(handle) = self.dead.pop() {
            let Some(at) = self.registry.find(handle) else { continue };
            let row = (at >> 2) as usize;
            if at & 3 == UNIT {
                self.units.x.swap_remove(row);
                self.units.y.swap_remove(row);
                self.units.vx.swap_remove(row);
                self.units.vy.swap_remove(row);
                self.units.health.swap_remove(row);
                self.units.timer.swap_remove(row);
                self.units.target.swap_remove(row);
                self.units.me.swap_remove(row);
                if row < self.units.me.len() {
                    self.registry.move_to(self.units.me[row], UNIT, row);
                }
                self.registry.destroy(handle);
                self.add_unit();
            } else {
                self.turrets.x.swap_remove(row);
                self.turrets.y.swap_remove(row);
                self.turrets.health.swap_remove(row);
                self.turrets.timer.swap_remove(row);
                self.turrets.target.swap_remove(row);
                self.turrets.me.swap_remove(row);
                if row < self.turrets.me.len() {
                    self.registry.move_to(self.turrets.me[row], TURRET, row);
                }
                self.registry.destroy(handle);
                self.add_turret();
            }
            self.removed += 1;
        }
    }
    fn frame(&mut self) {
        self.steer();
        travel(&mut self.units.x, &mut self.units.vx);
        travel(&mut self.units.y, &mut self.units.vy);
        heal(&mut self.units.health);
        heal(&mut self.turrets.health);
        self.units_fire();
        self.turrets_fire();
        self.guide();
        advance(&mut self.shots.x, &self.shots.vx);
        advance(&mut self.shots.y, &self.shots.vy);
        for life in &mut self.shots.life {
            *life -= STEP;
        }
        self.end_shots();
        self.bury();
    }
}

fn travel(place: &mut [f32], speed: &mut [f32]) {
    for (x, v) in place.iter_mut().zip(speed) {
        let next = *x + *v * STEP;
        let outside = next < 0.0 || next > WORLD;
        *x = if outside { *x } else { next };
        *v = if outside { -*v } else { *v };
    }
}

fn advance(place: &mut [f32], speed: &[f32]) {
    for (x, v) in place.iter_mut().zip(speed) {
        *x += *v * STEP;
    }
}

fn heal(health: &mut [f32]) {
    for h in health {
        *h = if *h + HEALING < FULL { *h + HEALING } else { FULL };
    }
}

fn mix(sum: u64, values: &[f32]) -> u64 {
    values.iter().fold(sum, |sum, v| sum.wrapping_mul(31).wrapping_add(v.to_bits() as u64))
}

fn mix_handles(sum: u64, values: &[Handle]) -> u64 {
    values.iter().fold(sum, |sum, v| {
        sum.wrapping_mul(31).wrapping_add(v.slot as u64).wrapping_mul(31).wrapping_add(v.generation as u64)
    })
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: u32 = args.get(1).map_or(60, |a| a.parse().unwrap_or(1));
    let timed = args.len() > 2;
    let mut world = World::new();
    for _ in 0..UNITS {
        world.add_unit();
    }
    for _ in 0..TURRETS {
        world.add_turret();
    }
    let (mut total, mut worst) = (Duration::ZERO, Duration::ZERO);
    for frame in 0..frames {
        let start = Instant::now();
        world.frame();
        let spent = start.elapsed();
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    let (units, turrets, shots) = (&world.units, &world.turrets, &world.shots);
    let mut sum = mix(mix(mix(0, &units.x), &units.y), &units.vx);
    sum = mix(mix(mix(sum, &units.vy), &units.health), &units.timer);
    sum = mix(mix(sum, &turrets.health), &turrets.timer);
    sum = mix(mix(mix(sum, &shots.x), &shots.y), &shots.life);
    let handles = mix_handles(mix_handles(mix_handles(0, &units.target), &units.me), &shots.me);
    println!("alive {} {} {}", units.me.len(), turrets.me.len(), shots.me.len());
    println!("spawned {} removed {} hits {}", world.spawned, world.removed, world.hits);
    println!("{sum:016x} {handles:016x}");
    if timed {
        let counted = (frames.max(2) - 1) as u128;
        eprintln!("frames {} mean {} worst {}", frames, total.as_nanos() / counted, worst.as_nanos());
    }
}
