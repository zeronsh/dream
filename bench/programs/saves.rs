use std::time::Instant;

const COUNT: usize = 20000;
const EVENTS: usize = 600;

#[derive(Clone, PartialEq)]
struct Place {
    x: f32,
    y: f32,
    z: f32,
}

#[derive(Clone, PartialEq)]
struct Item {
    kind: u16,
    count: u32,
}

#[derive(Clone, PartialEq)]
enum Mood {
    Idle,
    Hunting { prey: u32 },
    Fleeing { from: u32, until: u64 },
}

#[derive(Clone, PartialEq)]
struct Entity {
    id: u32,
    place: Place,
    speed: Place,
    name: String,
    health: u16,
    is_alive: bool,
    mood: Mood,
    leader: Option<u32>,
    items: Vec<Item>,
}

#[derive(Clone, PartialEq)]
struct World {
    frame: u32,
    dice: Dice,
    entities: Vec<Entity>,
}

#[derive(Clone, PartialEq)]
struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 16
    }
    fn spread(&mut self, reach: f32) -> f32 {
        ((self.next() & 0xffff) as i32 - 32768) as f32 * (reach / 32768.0)
    }
    fn place(&mut self, reach: f32) -> Place {
        Place { x: self.spread(reach), y: self.spread(reach), z: self.spread(reach) }
    }
    fn mood(&mut self) -> Mood {
        let r = self.next();
        let other = ((r >> 8) % COUNT as u64) as u32;
        match r % 4 {
            0 | 1 => Mood::Idle,
            2 => Mood::Hunting { prey: other },
            _ => Mood::Fleeing { from: other, until: r >> 24 },
        }
    }
}

fn made(id: usize, dice: &mut Dice) -> Entity {
    let r = dice.next();
    let mut name = String::new();
    let mut letters = dice.next();
    for _ in 0..3 + r % 10 {
        name.push((b'a' + (letters % 16) as u8) as char);
        letters >>= 4;
    }
    let items = (0..r >> 8 & 3).map(|k| Item { kind: (r >> (10 + k * 6) & 63) as u16, count: 1 + k as u32 }).collect();
    Entity {
        id: id as u32,
        place: dice.place(1000.0),
        speed: dice.place(60.0),
        name,
        health: 1000,
        is_alive: true,
        mood: dice.mood(),
        leader: (r >> 30 & 3 == 0).then_some(((r >> 32) % COUNT as u64) as u32),
        items,
    }
}

fn step(world: &mut World) {
    world.frame += 1;
    for e in &mut world.entities {
        e.place.x += e.speed.x * 0.015625;
        e.place.y += e.speed.y * 0.015625;
        e.place.z += e.speed.z * 0.015625;
    }
    for _ in 0..EVENTS {
        let r = world.dice.next();
        let mood = world.dice.mood();
        let e = &mut world.entities[(r % COUNT as u64) as usize];
        e.mood = mood;
        e.health = ((r >> 20) % 1001) as u16;
        e.is_alive = e.health > 0;
        for item in &mut e.items {
            item.count += 1;
        }
    }
}

fn put_count(out: &mut Vec<u8>, count: usize) {
    if count < 0xff {
        out.push(count as u8);
    } else {
        out.push(0xff);
        out.extend_from_slice(&(count as u64).to_le_bytes());
    }
}

fn put_place(out: &mut Vec<u8>, p: &Place) {
    let mut bytes = [0; 12];
    bytes[..4].copy_from_slice(&p.x.to_le_bytes());
    bytes[4..8].copy_from_slice(&p.y.to_le_bytes());
    bytes[8..].copy_from_slice(&p.z.to_le_bytes());
    out.extend_from_slice(&bytes);
}

fn to_bytes(world: &World) -> Vec<u8> {
    let mut out = Vec::with_capacity(world.entities.len() * 64);
    out.extend_from_slice(&world.frame.to_le_bytes());
    out.extend_from_slice(&world.dice.0.to_le_bytes());
    put_count(&mut out, world.entities.len());
    for e in &world.entities {
        out.extend_from_slice(&e.id.to_le_bytes());
        put_place(&mut out, &e.place);
        put_place(&mut out, &e.speed);
        put_count(&mut out, e.name.len());
        out.extend_from_slice(e.name.as_bytes());
        out.extend_from_slice(&e.health.to_le_bytes());
        out.push(e.is_alive as u8);
        match e.mood {
            Mood::Idle => out.push(0),
            Mood::Hunting { prey } => {
                out.push(1);
                out.extend_from_slice(&prey.to_le_bytes());
            }
            Mood::Fleeing { from, until } => {
                out.push(2);
                out.extend_from_slice(&from.to_le_bytes());
                out.extend_from_slice(&until.to_le_bytes());
            }
        }
        match e.leader {
            None => out.push(0),
            Some(leader) => {
                out.push(1);
                out.extend_from_slice(&leader.to_le_bytes());
            }
        }
        put_count(&mut out, e.items.len());
        for item in &e.items {
            out.extend_from_slice(&item.kind.to_le_bytes());
            out.extend_from_slice(&item.count.to_le_bytes());
        }
    }
    out
}

struct Reader<'a> {
    rest: &'a [u8],
}

impl<'a> Reader<'a> {
    #[inline]
    fn take<const N: usize>(&mut self) -> Option<[u8; N]> {
        let (first, rest) = self.rest.split_first_chunk::<N>()?;
        self.rest = rest;
        Some(*first)
    }
    #[inline]
    fn raw(&mut self, len: usize) -> Option<&'a [u8]> {
        let (first, rest) = self.rest.split_at_checked(len)?;
        self.rest = rest;
        Some(first)
    }
    #[inline]
    fn byte(&mut self) -> Option<u8> {
        Some(self.take::<1>()?[0])
    }
    #[inline]
    fn u32(&mut self) -> Option<u32> {
        Some(u32::from_le_bytes(self.take()?))
    }
    #[inline]
    fn u64(&mut self) -> Option<u64> {
        Some(u64::from_le_bytes(self.take()?))
    }
    #[inline]
    fn count(&mut self) -> Option<usize> {
        match self.byte()? {
            0xff => Some(self.u64()? as usize),
            short => Some(short as usize),
        }
    }
    #[inline]
    fn place(&mut self) -> Option<Place> {
        Some(Place { x: f32::from_bits(self.u32()?), y: f32::from_bits(self.u32()?), z: f32::from_bits(self.u32()?) })
    }
}

fn entity(from: &mut Reader) -> Option<Entity> {
    let id = from.u32()?;
    let place = from.place()?;
    let speed = from.place()?;
    let len = from.count()?;
    let name = std::str::from_utf8(from.raw(len)?).ok()?.to_string();
    let health = u16::from_le_bytes(from.take()?);
    let is_alive = match from.byte()? {
        0 => false,
        1 => true,
        _ => return None,
    };
    let mood = match from.byte()? {
        0 => Mood::Idle,
        1 => Mood::Hunting { prey: from.u32()? },
        2 => Mood::Fleeing { from: from.u32()?, until: from.u64()? },
        _ => return None,
    };
    let leader = match from.byte()? {
        0 => None,
        1 => Some(from.u32()?),
        _ => return None,
    };
    let count = from.count()?;
    let mut items = Vec::with_capacity(count.min(from.rest.len() / 6));
    for _ in 0..count {
        items.push(Item { kind: u16::from_le_bytes(from.take()?), count: from.u32()? });
    }
    Some(Entity { id, place, speed, name, health, is_alive, mood, leader, items })
}

fn from_bytes(bytes: &[u8]) -> Option<World> {
    let mut from = Reader { rest: bytes };
    let frame = from.u32()?;
    let dice = Dice(from.u64()?);
    let count = from.count()?;
    let mut entities = Vec::with_capacity(count.min(from.rest.len() / 34));
    for _ in 0..count {
        entities.push(entity(&mut from)?);
    }
    from.rest.is_empty().then_some(World { frame, dice, entities })
}

fn mixed(sum: u64, value: u64) -> u64 {
    (sum ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ sum >> 29
}

fn read_padded(bytes: &[u8]) -> u64 {
    let mut word = [0; 8];
    let len = bytes.len().min(8);
    word[..len].copy_from_slice(&bytes[..len]);
    u64::from_le_bytes(word)
}

fn hashed(bytes: &[u8]) -> u64 {
    bytes.chunks(8).fold(bytes.len() as u64, |sum, part| mixed(sum, read_padded(part)))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(12, |a| a.parse().unwrap_or(0));
    let mut dice = Dice(11);
    let entities = (0..COUNT).map(|id| made(id, &mut dice)).collect();
    let mut world = World { frame: 0, dice: dice.clone(), entities };
    let (mut saved, mut sum) = (0, 0);
    let (mut spent, mut worst, mut counted) = (0, 0, 0);
    for f in 0..frames {
        let start = Instant::now();
        step(&mut world);
        {
            let bytes = to_bytes(&world);
            let Some(again) = from_bytes(&bytes) else { panic!("refused") };
            if again != world {
                panic!("something else came back");
            }
            saved += bytes.len();
            sum = mixed(sum, read_padded(&bytes[bytes.len() / 2..]));
        }
        let nanos = start.elapsed().as_nanos() as u64;
        if f > 0 || frames == 1 {
            spent += nanos;
            worst = worst.max(nanos);
            counted += 1;
        }
    }
    let bytes = to_bytes(&world);
    println!("saved {saved} {sum:016x} {:016x}", hashed(&bytes));
    let (mut refused, mut others) = (0, 0);
    for turn in 0..32 {
        let mut broken = bytes.clone();
        let at = (dice.next() % bytes.len() as u64) as usize;
        if turn % 4 == 0 {
            broken.truncate(at);
        } else {
            broken[at] ^= 1 << (dice.next() % 8);
        }
        match from_bytes(&broken) {
            Some(again) => others = mixed(others, hashed(&to_bytes(&again))),
            None => refused += 1,
        }
    }
    println!("refused {refused} {others:016x}");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", spent / counted.max(1));
    }
}
