use std::time::Instant;

const PILES: usize = 10;
const BASE: usize = 14;
const COUNT: usize = 1 + PILES * (BASE * (BASE + 1) / 2 + 1);
const MOST_CONTACTS: usize = 8192;
const TABLE: usize = 16384;
const ITERATIONS: usize = 10;
const GRAVITY: f32 = -10.0;
const FRICTION: f32 = 0.6;

#[derive(Clone, Copy)]
struct Place {
    x: f32,
    y: f32,
    c: f32,
    s: f32,
}

#[derive(Clone, Copy)]
struct Motion {
    vx: f32,
    vy: f32,
    spin: f32,
    inv_mass: f32,
    inv_inertia: f32,
}

#[derive(Clone, Copy, Default)]
struct Vec2 {
    x: f32,
    y: f32,
}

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

#[derive(Clone, Copy, Default)]
struct Corner {
    at: Vec2,
    code: u32,
}

#[derive(Clone, Copy, Default)]
struct Touch {
    ra: Vec2,
    rb: Vec2,
    push: f32,
    rub: f32,
    mass_push: f32,
    mass_rub: f32,
    bias: f32,
    feature: u32,
}

#[derive(Clone, Copy)]
struct Contact {
    a: u32,
    b: u32,
    count: u32,
    normal: Vec2,
    touches: [Touch; 2],
}

struct World {
    places: Vec<Place>,
    motions: Vec<Motion>,
    halves: Vec<Vec2>,
    bounds: Vec<Bounds>,
    in_order: Vec<Bounds>,
    keys: Vec<Key>,
    table: Vec<u32>,
}

impl Vec2 {
    fn new(x: f32, y: f32) -> Vec2 {
        Vec2 { x, y }
    }
    fn dot(self, b: Vec2) -> f32 {
        self.x * b.x + self.y * b.y
    }
    fn minus(self, b: Vec2) -> Vec2 {
        Vec2::new(self.x - b.x, self.y - b.y)
    }
    fn times(self, k: f32) -> Vec2 {
        Vec2::new(self.x * k, self.y * k)
    }
}

impl Place {
    fn to_world(self, v: Vec2) -> Vec2 {
        Vec2::new(self.x + (self.c * v.x - self.s * v.y), self.y + (self.s * v.x + self.c * v.y))
    }
}

fn clip(edge: [Corner; 2], normal: Vec2, offset: f32, code: u32) -> Option<[Corner; 2]> {
    let mut out = [Corner::default(); 3];
    let mut n = 0;
    let (d0, d1) = (normal.dot(edge[0].at) - offset, normal.dot(edge[1].at) - offset);
    if d0 <= 0.0 {
        out[n] = edge[0];
        n += 1;
    }
    if d1 <= 0.0 {
        out[n] = edge[1];
        n += 1;
    }
    if d0 * d1 < 0.0 {
        let t = d0 / (d0 - d1);
        let at = Vec2::new(edge[0].at.x + t * (edge[1].at.x - edge[0].at.x), edge[0].at.y + t * (edge[1].at.y - edge[0].at.y));
        out[n] = Corner { at, code };
        n += 1;
    }
    if n < 2 { None } else { Some([out[0], out[1]]) }
}

fn facing_edge(p: Place, half: Vec2, normal: Vec2) -> ([Corner; 2], u32) {
    let nx = -(p.c * normal.x + p.s * normal.y);
    let ny = -(p.c * normal.y - p.s * normal.x);
    let (edge, first, second) = if nx.abs() > ny.abs() {
        if nx > 0.0 {
            (0, Vec2::new(half.x, -half.y), Vec2::new(half.x, half.y))
        } else {
            (1, Vec2::new(-half.x, half.y), Vec2::new(-half.x, -half.y))
        }
    } else if ny > 0.0 {
        (2, Vec2::new(half.x, half.y), Vec2::new(-half.x, half.y))
    } else {
        (3, Vec2::new(-half.x, -half.y), Vec2::new(half.x, -half.y))
    };
    ([Corner { at: p.to_world(first), code: 0 }, Corner { at: p.to_world(second), code: 1 }], edge)
}

fn slot_of(a: u32, b: u32) -> usize {
    ((a << 16 | b).wrapping_mul(0x9e3779b1) >> 18) as usize
}

fn take_impulses(contact: &mut Contact, old: &[Contact], table: &[u32]) {
    let mut slot = slot_of(contact.a, contact.b);
    while table[slot] != 0 {
        let before = &old[table[slot] as usize - 1];
        if before.a == contact.a && before.b == contact.b {
            for touch in &mut contact.touches[..contact.count as usize] {
                for past in &before.touches[..before.count as usize] {
                    if past.feature == touch.feature {
                        touch.push = past.push;
                        touch.rub = past.rub;
                    }
                }
            }
            return;
        }
        slot = (slot + 1) % TABLE;
    }
}

#[inline(always)]
fn apply(a: &mut Motion, b: &mut Motion, t: &Touch, impulse: Vec2) {
    a.vx -= a.inv_mass * impulse.x;
    a.vy -= a.inv_mass * impulse.y;
    a.spin -= a.inv_inertia * (t.ra.x * impulse.y - t.ra.y * impulse.x);
    b.vx += b.inv_mass * impulse.x;
    b.vy += b.inv_mass * impulse.y;
    b.spin += b.inv_inertia * (t.rb.x * impulse.y - t.rb.y * impulse.x);
}

#[inline(always)]
fn approach(a: &Motion, b: &Motion, t: &Touch) -> Vec2 {
    Vec2::new(b.vx - b.spin * t.rb.y - (a.vx - a.spin * t.ra.y), b.vy + b.spin * t.rb.x - (a.vy + a.spin * t.ra.x))
}

impl World {
    fn collide(&self, a: u32, b: u32, inv_dt: f32) -> Option<Contact> {
        let (pa, pb) = (self.places[a as usize], self.places[b as usize]);
        let (ha, hb) = (self.halves[a as usize], self.halves[b as usize]);
        let (dx, dy) = (pb.x - pa.x, pb.y - pa.y);
        let da = Vec2::new(pa.c * dx + pa.s * dy, pa.c * dy - pa.s * dx);
        let db = Vec2::new(pb.c * dx + pb.s * dy, pb.c * dy - pb.s * dx);
        let rc = (pa.c * pb.c + pa.s * pb.s).abs();
        let rs = (pa.c * pb.s - pa.s * pb.c).abs();
        let face_a = Vec2::new(da.x.abs() - ha.x - (rc * hb.x + rs * hb.y), da.y.abs() - ha.y - (rs * hb.x + rc * hb.y));
        if face_a.x > 0.0 || face_a.y > 0.0 {
            return None;
        }
        let face_b = Vec2::new(db.x.abs() - hb.x - (rc * ha.x + rs * ha.y), db.y.abs() - hb.y - (rs * ha.x + rc * ha.y));
        if face_b.x > 0.0 || face_b.y > 0.0 {
            return None;
        }
        let (mut axis, mut gap) = (0, face_a.x);
        if face_a.y > 0.95 * gap + 0.01 * ha.y {
            (axis, gap) = (1, face_a.y);
        }
        if face_b.x > 0.95 * gap + 0.01 * hb.x {
            (axis, gap) = (2, face_b.x);
        }
        if face_b.y > 0.95 * gap + 0.01 * hb.y {
            axis = 3;
        }
        let (from_b, upright) = (axis >= 2, axis & 1 == 1);
        let (own, other, own_half, other_half, d) = if from_b { (pb, pa, hb, ha, db) } else { (pa, pb, ha, hb, da) };
        let (along, across) = (Vec2::new(own.c, own.s), Vec2::new(-own.s, own.c));
        let (face, side, face_half, side_half, toward) =
            if upright { (across, along, own_half.y, own_half.x, d.y) } else { (along, across, own_half.x, own_half.y, d.x) };
        let normal = if toward > 0.0 { face } else { face.times(-1.0) };
        let front = if from_b { normal.times(-1.0) } else { normal };
        let center = Vec2::new(own.x, own.y);
        let (front_at, side_at) = (center.dot(front) + face_half, center.dot(side));
        let (edge, facing) = facing_edge(other, other_half, front);
        let edge = clip(edge, side.times(-1.0), side_half - side_at, 2)?;
        let edge = clip(edge, side, side_half + side_at, 3)?;
        let (ma, mb) = (self.motions[a as usize], self.motions[b as usize]);
        let inv_mass = ma.inv_mass + mb.inv_mass;
        let tangent = Vec2::new(normal.y, -normal.x);
        let mut contact = Contact { a, b, count: 0, normal, touches: [Touch::default(); 2] };
        for corner in edge {
            let depth = front.dot(corner.at) - front_at;
            if depth > 0.0 {
                continue;
            }
            let at = corner.at.minus(front.times(depth));
            let (ra, rb) = (Vec2::new(at.x - pa.x, at.y - pa.y), Vec2::new(at.x - pb.x, at.y - pb.y));
            let (an, bn) = (ra.x * normal.y - ra.y * normal.x, rb.x * normal.y - rb.y * normal.x);
            let (at, bt) = (ra.x * tangent.y - ra.y * tangent.x, rb.x * tangent.y - rb.y * tangent.x);
            let excess = depth + 0.01;
            contact.touches[contact.count as usize] = Touch {
                ra,
                rb,
                push: 0.0,
                rub: 0.0,
                mass_push: 1.0 / (inv_mass + ma.inv_inertia * (an * an) + mb.inv_inertia * (bn * bn)),
                mass_rub: 1.0 / (inv_mass + ma.inv_inertia * (at * at) + mb.inv_inertia * (bt * bt)),
                bias: -0.2 * inv_dt * if excess < 0.0 { excess } else { 0.0 },
                feature: axis << 8 | facing << 4 | corner.code,
            };
            contact.count += 1;
        }
        if contact.count > 0 { Some(contact) } else { None }
    }
    fn remember(&mut self, old: &[Contact]) {
        self.table.fill(0);
        for (i, contact) in old.iter().enumerate() {
            let mut slot = slot_of(contact.a, contact.b);
            while self.table[slot] != 0 {
                slot = (slot + 1) % TABLE;
            }
            self.table[slot] = i as u32 + 1;
        }
    }
    fn sort_axis(&mut self) {
        for ((bounds, p), half) in self.bounds.iter_mut().zip(&self.places).zip(&self.halves) {
            let (c, s) = (p.c.abs(), p.s.abs());
            let (wide, high) = (c * half.x + s * half.y, s * half.x + c * half.y);
            *bounds = Bounds { left: p.x - wide, right: p.x + wide, bottom: p.y - high, top: p.y + high };
        }
        for key in &mut self.keys {
            key.at = self.bounds[key.id as usize].left;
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
        for (bounds, key) in self.in_order.iter_mut().zip(&self.keys) {
            *bounds = self.bounds[key.id as usize];
        }
    }
    fn find_contacts(&mut self, fresh: &mut Vec<Contact>, old: &[Contact], inv_dt: f32) {
        self.remember(old);
        fresh.clear();
        for (i, one) in self.in_order.iter().enumerate() {
            let id = self.keys[i].id;
            for (other, key) in self.in_order[i + 1..].iter().zip(&self.keys[i + 1..]) {
                if other.left > one.right {
                    break;
                }
                if one.bottom > other.top || other.bottom > one.top {
                    continue;
                }
                if let Some(mut contact) = self.collide(id.min(key.id), id.max(key.id), inv_dt) {
                    take_impulses(&mut contact, old, &self.table);
                    fresh.push(contact);
                }
            }
        }
    }
    fn warm_start(&mut self, contacts: &[Contact]) {
        for c in contacts {
            let (mut a, mut b) = (self.motions[c.a as usize], self.motions[c.b as usize]);
            for t in &c.touches[..c.count as usize] {
                let impulse = Vec2::new(t.push * c.normal.x + t.rub * c.normal.y, t.push * c.normal.y - t.rub * c.normal.x);
                apply(&mut a, &mut b, t, impulse);
            }
            self.motions[c.a as usize] = a;
            self.motions[c.b as usize] = b;
        }
    }
    fn solve(&mut self, contacts: &mut [Contact]) {
        for c in contacts {
            let (mut a, mut b) = (self.motions[c.a as usize], self.motions[c.b as usize]);
            let (normal, tangent) = (c.normal, Vec2::new(c.normal.y, -c.normal.x));
            for t in &mut c.touches[..c.count as usize] {
                let push = t.push + t.mass_push * (t.bias - approach(&a, &b, t).dot(normal));
                let push = if push > 0.0 { push } else { 0.0 };
                apply(&mut a, &mut b, t, normal.times(push - t.push));
                t.push = push;
                let most = FRICTION * push;
                let rub = t.rub - t.mass_rub * approach(&a, &b, t).dot(tangent);
                let rub = if rub > most { most } else { rub };
                let rub = if rub < -most { -most } else { rub };
                apply(&mut a, &mut b, t, tangent.times(rub - t.rub));
                t.rub = rub;
            }
            self.motions[c.a as usize] = a;
            self.motions[c.b as usize] = b;
        }
    }
    fn fall(&mut self, dt: f32) {
        for m in &mut self.motions {
            m.vy += if m.inv_mass > 0.0 { GRAVITY * dt } else { 0.0 };
        }
    }
    fn advance(&mut self, dt: f32) {
        for (p, m) in self.places.iter_mut().zip(&self.motions) {
            let turn = m.spin * dt;
            let (c, s) = (p.c - turn * p.s, p.s + turn * p.c);
            let unit = 1.0 / (c * c + s * s).sqrt();
            *p = Place { x: p.x + m.vx * dt, y: p.y + m.vy * dt, c: c * unit, s: s * unit };
        }
    }
    fn put_box(&mut self, x: f32, y: f32, half: f32, density: f32) {
        let mass = density * 4.0 * half * half;
        self.places.push(Place { x, y, c: 1.0, s: 0.0 });
        self.halves.push(Vec2::new(half, half));
        let inv_inertia = 3.0 / (mass * (half * half + half * half));
        self.motions.push(Motion { vx: 0.0, vy: 0.0, spin: 0.0, inv_mass: 1.0 / mass, inv_inertia });
    }
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(100, |a| a.parse().unwrap());
    let (mut fresh, mut old) = (Vec::with_capacity(MOST_CONTACTS), Vec::with_capacity(MOST_CONTACTS));
    let mut world = World {
        places: vec![Place { x: 0.0, y: -1.0, c: 1.0, s: 0.0 }],
        motions: vec![Motion { vx: 0.0, vy: 0.0, spin: 0.0, inv_mass: 0.0, inv_inertia: 0.0 }],
        halves: vec![Vec2::new(200.0, 1.0)],
        bounds: vec![Bounds::default(); COUNT],
        in_order: vec![Bounds::default(); COUNT],
        keys: Vec::with_capacity(COUNT),
        table: vec![0; TABLE],
    };
    for pile in 0..PILES {
        let middle = pile as f32 * 22.0 - 99.0;
        for row in 0..BASE {
            for i in 0..BASE - row {
                let x = middle + (i as f32 - (BASE - 1 - row) as f32 * 0.5) * 1.125;
                world.put_box(x, 0.5 + row as f32 * 1.05, 0.5, 1.0);
            }
        }
        world.put_box(middle - 9.0 + pile as f32, 20.0 + pile as f32 * 3.0, 1.0, 4.0);
        world.motions.last_mut().unwrap().vx = 6.0;
    }
    for (i, (p, half)) in world.places.iter().zip(&world.halves).enumerate() {
        world.keys.push(Key { at: p.x - half.x, id: i as u32 });
    }
    world.keys.sort_by(|p, q| p.at.total_cmp(&q.at).then(p.id.cmp(&q.id)));
    let dt = 1.0 / 60.0;
    let (mut touching, mut total, mut worst) = (0, 0, 0);
    for frame in 0..frames {
        let start = Instant::now();
        world.sort_axis();
        world.find_contacts(&mut fresh, &old, 60.0);
        world.fall(dt);
        world.warm_start(&fresh);
        for _ in 0..ITERATIONS {
            world.solve(&mut fresh);
        }
        world.advance(dt);
        touching += fresh.len();
        std::mem::swap(&mut fresh, &mut old);
        let spent = start.elapsed().as_nanos() as u64;
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    let (mut sum, mut highest) = (0u64, 0.0f32);
    for (p, m) in world.places.iter().zip(&world.motions) {
        sum = (sum ^ ((p.x.to_bits() as u64) << 32 | p.y.to_bits() as u64)).wrapping_mul(0x100000001b3);
        sum = (sum ^ ((p.c.to_bits() as u64) << 32 | m.spin.to_bits() as u64)).wrapping_mul(0x100000001b3);
        highest = highest.max(p.y);
    }
    println!("{touching} contacts, highest {highest:.3}, places {sum:016x}");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", total / (frames.max(2) as u64 - 1));
    }
}
