use std::time::{Duration, Instant};

const AGENTS: usize = 50000;
const MOST: usize = AGENTS * 4;
const STEP: f32 = 0.0166666675;

#[derive(Clone, Copy)]
struct Spot {
    x: f32,
    y: f32,
}

#[derive(Clone, Copy)]
enum State {
    Idle { until: f32 },
    Patrol { to: Spot, legs: u32 },
    Chase { target: u32, patience: f32 },
    Attack { target: u32, ready: f32, swings: u32 },
    Flee { from: u32, until: f32 },
    Stunned { until: f32 },
    Talk { with: u32, line: u32, until: f32 },
    Dead { until: f32 },
}
use State::*;

#[derive(Clone, Copy)]
enum Event {
    Hit { from: u32, damage: f32 },
    Help { from: u32, foe: u32 },
    Greet { from: u32 },
    Reply { from: u32, line: u32 },
    Bye,
}
use Event::*;

#[derive(Clone, Copy)]
struct Message {
    to: u32,
    event: Event,
}

struct Mind {
    state: State,
    health: f32,
    random: u32,
}

struct Post {
    items: Vec<Message>,
    count: usize,
}

struct Scene {
    spots: Vec<Spot>,
    minds: Vec<Mind>,
    inbox: Post,
    outbox: Post,
    sent: u64,
    deaths: u64,
    lines: u64,
}

fn next(state: &mut u32) -> u32 {
    *state ^= *state << 13;
    *state ^= *state >> 17;
    *state ^= *state << 5;
    *state
}

fn unit(state: &mut u32) -> f32 {
    (next(state) >> 8) as f32 * 0.000000059604645
}

fn neighbour(i: usize, random: &mut u32) -> u32 {
    let other = i / 64 * 64 + (next(random) >> 20 & 63) as usize;
    other.min(AGENTS - 1) as u32
}

fn home(i: usize) -> Spot {
    Spot { x: (i / 64 % 32) as f32 * 40.0, y: (i / 64 / 32) as f32 * 40.0 }
}

fn wander(i: usize, random: &mut u32) -> Spot {
    let at = home(i);
    let x = at.x + unit(random) * 30.0;
    Spot { x, y: at.y + unit(random) * 30.0 }
}

fn walk(spot: &mut Spot, to: Spot, speed: f32) -> f32 {
    let (dx, dy) = (to.x - spot.x, to.y - spot.y);
    let far = (dx * dx + dy * dy + 0.0001).sqrt();
    let step = speed * STEP / far;
    spot.x += dx * step;
    spot.y += dy * step;
    far
}

impl Post {
    fn new() -> Post {
        Post { items: vec![Message { to: 0, event: Bye }; MOST], count: 0 }
    }
    fn send(&mut self, to: u32, event: Event) {
        if self.count < self.items.len() {
            self.items[self.count] = Message { to, event };
            self.count += 1;
        }
    }
}

fn decide(i: usize, random: &mut u32, now: f32) -> State {
    let dice = next(random) >> 24;
    if dice < 100 {
        Patrol { to: wander(i, random), legs: 1 + (dice & 3) }
    } else if dice < 200 {
        Chase { target: neighbour(i, random), patience: 2.0 }
    } else {
        Idle { until: now + 0.2 + unit(random) }
    }
}

impl Scene {
    fn think(&mut self, now: f32) {
        for (i, mind) in self.minds.iter_mut().enumerate() {
            match mind.state {
                Idle { until } => {
                    if now >= until {
                        if next(&mut mind.random) >> 30 == 0 {
                            let with = neighbour(i, &mut mind.random);
                            self.outbox.send(with, Greet { from: i as u32 });
                            mind.state = Talk { with, line: 0, until: now + 1.0 };
                        } else {
                            mind.state = decide(i, &mut mind.random, now);
                        }
                    }
                }
                Patrol { to, legs } => {
                    if walk(&mut self.spots[i], to, 6.0) < 0.5 {
                        mind.state = if legs > 1 { Patrol { to: wander(i, &mut mind.random), legs: legs - 1 } } else { Idle { until: now + 0.5 } };
                    }
                }
                Chase { target, patience } => {
                    let to = self.spots[target as usize];
                    let far = walk(&mut self.spots[i], to, 10.0);
                    mind.state = if far < 1.5 {
                        Attack { target, ready: now + 0.1, swings: 3 }
                    } else if patience <= 0.0 {
                        Idle { until: now + 0.3 }
                    } else {
                        Chase { target, patience: patience - STEP }
                    };
                }
                Attack { target, ready, swings } => {
                    if now >= ready {
                        let (to, at) = (self.spots[target as usize], self.spots[i]);
                        let (dx, dy) = (to.x - at.x, to.y - at.y);
                        if dx * dx + dy * dy > 9.0 {
                            mind.state = Chase { target, patience: 1.0 };
                        } else {
                            let damage = 5.0 + unit(&mut mind.random) * 20.0;
                            self.outbox.send(target, Hit { from: i as u32, damage });
                            mind.state = if swings > 1 { Attack { target, ready: now + 0.25, swings: swings - 1 } } else { Idle { until: now + 0.4 } };
                        }
                    }
                }
                Flee { from, until } => {
                    let (foe, at) = (self.spots[from as usize], self.spots[i]);
                    walk(&mut self.spots[i], Spot { x: at.x * 2.0 - foe.x, y: at.y * 2.0 - foe.y }, 9.0);
                    if now >= until {
                        mind.health = (mind.health + 30.0).min(100.0);
                        mind.state = Patrol { to: wander(i, &mut mind.random), legs: 1 };
                    }
                }
                Stunned { until } => {
                    if now >= until {
                        mind.state = decide(i, &mut mind.random, now);
                    }
                }
                Talk { with, line, until } => {
                    if now >= until {
                        self.lines += 1;
                        if line < 3 {
                            self.outbox.send(with, Reply { from: i as u32, line });
                            mind.state = Talk { with, line: line + 1, until: now + 0.3 };
                        } else {
                            self.outbox.send(with, Bye);
                            mind.state = decide(i, &mut mind.random, now);
                        }
                    }
                }
                Dead { until } => {
                    if now >= until {
                        self.spots[i] = wander(i, &mut mind.random);
                        mind.health = 100.0;
                        mind.state = Idle { until: now + 0.1 };
                    }
                }
            }
        }
    }
    fn deliver(&mut self, now: f32) {
        for &Message { to, event } in &self.inbox.items[..self.inbox.count] {
            let i = to as usize;
            let mind = &mut self.minds[i];
            if let Dead { .. } = mind.state {
                continue;
            }
            match event {
                Hit { from, damage } => {
                    mind.health -= damage;
                    if mind.health <= 0.0 {
                        self.deaths += 1;
                        mind.state = Dead { until: now + 2.0 };
                    } else if mind.health < 30.0 {
                        self.outbox.send(neighbour(i, &mut mind.random), Help { from: to, foe: from });
                        mind.state = Flee { from, until: now + 1.5 };
                    } else if damage > 22.0 {
                        mind.state = Stunned { until: now + 0.5 };
                    } else {
                        match mind.state {
                            Attack { .. } | Chase { .. } | Stunned { .. } => {}
                            _ => mind.state = Chase { target: from, patience: 3.0 },
                        }
                    }
                }
                Help { from, foe } => match mind.state {
                    Idle { .. } | Patrol { .. } | Talk { .. } if foe != to => mind.state = Chase { target: foe, patience: 1.5 },
                    Chase { target, patience } if target == from => mind.state = Chase { target: foe, patience },
                    _ => {}
                },
                Greet { from } => match mind.state {
                    Idle { .. } | Patrol { .. } => mind.state = Talk { with: from, line: 1, until: now + 0.3 },
                    _ => self.outbox.send(from, Bye),
                },
                Reply { from, line } => {
                    if let Talk { with, .. } = mind.state
                        && with == from
                    {
                        mind.state = Talk { with, line: line + 1, until: now + 0.2 };
                    }
                }
                Bye => {
                    if let Talk { .. } = mind.state {
                        mind.state = Idle { until: now + 0.2 };
                    }
                }
            }
        }
        self.inbox.count = 0;
    }
    fn frame(&mut self, now: f32) {
        std::mem::swap(&mut self.inbox, &mut self.outbox);
        self.deliver(now);
        self.think(now);
        self.sent += self.outbox.count as u64;
    }
}

fn number(state: State) -> u64 {
    match state {
        Idle { .. } => 0,
        Patrol { legs, .. } => 8 + legs as u64,
        Chase { target, .. } => 1 << 32 | target as u64,
        Attack { target, swings, .. } => 2 << 32 | target as u64 ^ (swings as u64) << 20,
        Flee { from, .. } => 3 << 32 | from as u64,
        Stunned { .. } => 4,
        Talk { with, line, .. } => 5 << 32 | with as u64 ^ (line as u64) << 20,
        Dead { .. } => 6,
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: u32 = args.get(1).map_or(60, |a| a.parse().unwrap_or(1));
    let timed = args.len() > 2;
    let mut scene = Scene { spots: vec![], minds: vec![], inbox: Post::new(), outbox: Post::new(), sent: 0, deaths: 0, lines: 0 };
    for i in 0..AGENTS {
        let mut random = 2463534242u32.wrapping_add((i as u32).wrapping_mul(2654435769));
        if random == 0 {
            random = 1;
        }
        for _ in 0..4 {
            next(&mut random);
        }
        scene.spots.push(wander(i, &mut random));
        let until = unit(&mut random);
        scene.minds.push(Mind { state: Idle { until }, health: 100.0, random });
    }
    let (mut total, mut worst) = (Duration::ZERO, Duration::ZERO);
    for frame in 0..frames {
        let start = Instant::now();
        scene.frame(frame as f32 * STEP);
        let spent = start.elapsed();
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    let (mut sum, mut states) = (0u64, 0u64);
    for s in &scene.spots {
        sum = sum.wrapping_mul(31).wrapping_add(s.x.to_bits() as u64);
        sum = sum.wrapping_mul(31).wrapping_add(s.y.to_bits() as u64);
    }
    for m in &scene.minds {
        sum = sum.wrapping_mul(31).wrapping_add(m.health.to_bits() as u64);
        states = states.wrapping_mul(31).wrapping_add(number(m.state));
        states = states.wrapping_mul(31).wrapping_add(m.random as u64);
    }
    println!("sent {} deaths {} lines {}", scene.sent, scene.deaths, scene.lines);
    println!("{sum:016x} {states:016x}");
    if timed {
        let counted = (frames.max(2) - 1) as u128;
        eprintln!("frames {} mean {} worst {}", frames, total.as_nanos() / counted, worst.as_nanos());
    }
}
