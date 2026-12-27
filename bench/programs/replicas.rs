use std::time::Instant;

const COUNT: usize = 3000;
const CLIENTS: usize = 32;
const ROOM: usize = 1200;
const EDGE: f32 = 512.0;
const DT: f32 = 0.03125;

struct Dice(u64);
impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 24
    }
}

#[derive(Clone, Copy, PartialEq, Default)]
struct Seen {
    x: u32,
    y: u32,
    turn: u16,
    health: u16,
    weapon: u8,
    flags: u8,
}

#[derive(Default)]
struct Moving {
    x: Vec<f32>,
    y: Vec<f32>,
    vx: Vec<f32>,
    vy: Vec<f32>,
    seen: Vec<Seen>,
}

struct Client {
    of: usize,
    urgent: Vec<f32>,
    known: Vec<Seen>,
    shows: Vec<Seen>,
    next_packet: u32,
}

#[derive(Default)]
struct Writer {
    bytes: Vec<u8>,
    held: u64,
    count: u32,
}

impl Writer {
    fn put(&mut self, value: u64, bits: u32) {
        self.held |= value << self.count;
        self.count += bits;
        while self.count >= 8 {
            self.bytes.push(self.held as u8);
            self.held >>= 8;
            self.count -= 8;
        }
    }
    fn number(&mut self, value: u32) {
        let bits = 32 - (value | 1).leading_zeros();
        self.put(bits as u64 - 1, 5);
        self.put(value as u64, bits);
    }
    fn signed(&mut self, value: i32) {
        self.number((value << 1 ^ value >> 31) as u32);
    }
    fn end(&mut self) {
        if self.count > 0 {
            self.put(0, 8 - self.count);
        }
    }
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
    held: u64,
    count: u32,
}

impl Reader<'_> {
    fn take(&mut self, bits: u32) -> Option<u64> {
        while self.count < bits {
            self.held |= (*self.bytes.get(self.at)? as u64) << self.count;
            self.at += 1;
            self.count += 8;
        }
        let value = self.held & ((1 << bits) - 1);
        self.held >>= bits;
        self.count -= bits;
        Some(value)
    }
    fn number(&mut self) -> Option<u32> {
        let bits = self.take(5)? as u32 + 1;
        Some(self.take(bits)? as u32)
    }
    fn signed(&mut self) -> Option<i32> {
        let n = self.number()?;
        Some((n >> 1) as i32 ^ -((n & 1) as i32))
    }
}

fn advance(m: &mut Moving, dice: &mut Dice) {
    let n = m.x.len().min(m.y.len()).min(m.vx.len()).min(m.vy.len());
    let (x, y, vx, vy) = (&mut m.x[..n], &mut m.y[..n], &mut m.vx[..n], &mut m.vy[..n]);
    for i in 0..n {
        x[i] += vx[i] * DT;
        y[i] += vy[i] * DT;
        if x[i] < 0.0 || x[i] > EDGE {
            vx[i] = -vx[i];
        }
        if y[i] < 0.0 || y[i] > EDGE {
            vy[i] = -vy[i];
        }
        x[i] = x[i].clamp(0.0, EDGE);
        y[i] = y[i].clamp(0.0, EDGE);
    }
    for (i, s) in m.seen.iter_mut().enumerate() {
        s.x = (m.x[i] * 128.0) as u32;
        s.y = (m.y[i] * 128.0) as u32;
    }
    for _ in 0..COUNT / 10 {
        let r = dice.next();
        let s = &mut m.seen[(r % COUNT as u64) as usize];
        match r >> 16 & 7 {
            0..=3 => s.turn = (r >> 20) as u16,
            4 | 5 => s.health = ((r >> 20) % 101) as u16,
            6 => s.weapon = (r >> 20 & 15) as u8,
            _ => s.flags ^= 1 << (r >> 20 & 7),
        }
    }
}

fn weigh(c: &mut Client, m: &Moving) {
    let n = m.x.len().min(m.y.len()).min(c.urgent.len());
    let (px, py) = (m.x[c.of], m.y[c.of]);
    let (x, y, urgent) = (&m.x[..n], &m.y[..n], &mut c.urgent[..n]);
    for i in 0..n {
        let (dx, dy) = (x[i] - px, y[i] - py);
        urgent[i] += 1.0 / (1.0 + (dx * dx + dy * dy) * 0.001);
    }
}

struct Pick {
    weight: f32,
    index: u32,
}

fn picked(c: &Client, m: &Moving, picks: &mut Vec<Pick>) {
    picks.clear();
    for (i, &weight) in c.urgent.iter().enumerate() {
        if weight > 0.75 && c.known[i] != m.seen[i] {
            picks.push(Pick { weight, index: i as u32 });
        }
    }
    picks.sort_unstable_by(|a, b| b.weight.total_cmp(&a.weight).then(a.index.cmp(&b.index)));
}

fn write(c: &mut Client, m: &Moving, picks: &[Pick], w: &mut Writer) -> usize {
    w.bytes.clear();
    (w.held, w.count) = (0, 0);
    c.next_packet += 1;
    w.put(c.next_packet as u64, 32);
    let mut sent = 0;
    for p in picks {
        if w.bytes.len() > ROOM - 24 {
            break;
        }
        let i = p.index as usize;
        let (old, new) = (c.known[i], m.seen[i]);
        w.put(1, 1);
        w.put(i as u64, 12);
        let moved = old.x != new.x || old.y != new.y;
        w.put(moved as u64, 1);
        if moved {
            w.signed(new.x as i32 - old.x as i32);
            w.signed(new.y as i32 - old.y as i32);
        }
        w.put((old.turn != new.turn) as u64, 1);
        if old.turn != new.turn {
            w.put(new.turn as u64, 16);
        }
        w.put((old.health != new.health) as u64, 1);
        if old.health != new.health {
            w.put(new.health as u64, 7);
        }
        w.put((old.weapon != new.weapon) as u64, 1);
        if old.weapon != new.weapon {
            w.put(new.weapon as u64, 4);
        }
        w.put((old.flags != new.flags) as u64, 1);
        if old.flags != new.flags {
            w.put(new.flags as u64, 8);
        }
        sent += 1;
    }
    w.put(0, 1);
    w.end();
    sent
}

fn read(c: &mut Client, bytes: &[u8]) -> Option<u32> {
    let mut r = Reader { bytes, at: 0, held: 0, count: 0 };
    let packet = r.take(32)? as u32;
    while r.take(1)? == 1 {
        let i = r.take(12)? as usize;
        let mut s = *c.shows.get(i)?;
        if r.take(1)? == 1 {
            s.x = (s.x as i32).wrapping_add(r.signed()?) as u32;
            s.y = (s.y as i32).wrapping_add(r.signed()?) as u32;
        }
        if r.take(1)? == 1 {
            s.turn = r.take(16)? as u16;
        }
        if r.take(1)? == 1 {
            s.health = r.take(7)? as u16;
        }
        if r.take(1)? == 1 {
            s.weapon = r.take(4)? as u8;
        }
        if r.take(1)? == 1 {
            s.flags = r.take(8)? as u8;
        }
        c.shows[i] = s;
    }
    Some(packet)
}

fn mixed(sum: u64, value: u64) -> u64 {
    (sum ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ sum >> 29
}

fn hashed(bytes: &[u8]) -> u64 {
    let (parts, rest) = bytes.as_chunks::<8>();
    let mut sum = bytes.len() as u64;
    for part in parts {
        sum = mixed(sum, u64::from_le_bytes(*part));
    }
    if !rest.is_empty() {
        let mut last = [0; 8];
        last[..rest.len()].copy_from_slice(rest);
        sum = mixed(sum, u64::from_le_bytes(last));
    }
    sum
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(60, |a| a.parse().unwrap());
    let mut dice = Dice(21);
    let mut m = Moving::default();
    for _ in 0..COUNT {
        let part = |r: u64, reach: f32| (r & 0xffff) as f32 * (reach / 65536.0);
        m.x.push(part(dice.next(), EDGE));
        m.y.push(part(dice.next(), EDGE));
        m.vx.push(part(dice.next(), 24.0) - 12.0);
        m.vy.push(part(dice.next(), 24.0) - 12.0);
        m.seen.push(Seen { health: 100, ..Seen::default() });
    }
    let none = Seen::default();
    let mut clients: Vec<Client> = (0..CLIENTS).map(|k| Client { of: k * 91, urgent: vec![0.0; COUNT], known: vec![none; COUNT], shows: vec![none; COUNT], next_packet: 0 }).collect();
    let mut picks = vec![];
    let mut w = Writer::default();
    let (mut sum, mut bytes, mut sent, mut lost) = (0u64, 0usize, 0usize, 0usize);
    let (mut spent, mut worst, mut counted) = (0u64, 0u64, 0u64);
    for f in 0..frames {
        let start = Instant::now();
        advance(&mut m, &mut dice);
        for c in &mut clients {
            weigh(c, &m);
            picked(c, &m, &mut picks);
            let count = write(c, &m, &picks, &mut w);
            bytes += w.bytes.len();
            sum = mixed(sum, hashed(&w.bytes));
            if dice.next() % 16 == 0 {
                lost += 1;
                continue;
            }
            if read(c, &w.bytes) != Some(c.next_packet) {
                panic!("a packet was refused");
            }
            for p in &picks[..count] {
                let i = p.index as usize;
                c.known[i] = m.seen[i];
                c.urgent[i] = 0.0;
                if c.shows[i] != m.seen[i] {
                    panic!("something else came over");
                }
            }
            sent += count;
        }
        let nanos = start.elapsed().as_nanos() as u64;
        if f > 0 || frames == 1 {
            spent += nanos;
            worst = worst.max(nanos);
            counted += 1;
        }
    }
    println!("{sent} sent {bytes} bytes {lost} lost {sum:016x}");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", spent / counted.max(1));
    }
}
