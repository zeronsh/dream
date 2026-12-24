use std::time::Instant;

const COUNT: usize = 20000;
const EVENTS: usize = 600;
const MOVING: u8 = 1;
const DT: f32 = 0.015625;
const EDGE: f32 = 1000.0;
const FAR: f32 = 1048576.0;
const WIDTHS: [u32; 4] = [6, 10, 16, 32];
const MAGIC: u32 = 0x3176_6173;

#[derive(Clone, PartialEq, Default)]
struct Entity {
    x: f32,
    y: f32,
    z: f32,
    vx: f32,
    vy: f32,
    vz: f32,
    target: Option<u32>,
    name: [u64; 2],
    health: u16,
    kind: u16,
    team: u16,
    flags: u8,
    name_len: u8,
}

#[derive(Clone, Copy, PartialEq, Default)]
struct Wire {
    x: i32,
    y: i32,
    z: i32,
    vx: i16,
    vy: i16,
    vz: i16,
    health: u16,
    team: u16,
    flags: u8,
    name_len: u8,
    target: Option<u32>,
    name: [u64; 2],
}

struct Damaged {
    at: usize,
}

struct Dice(u64);

impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 16
    }
}

fn kept(word: u64, bytes: usize) -> u64 {
    if bytes >= 8 { word } else { word & ((1 << (bytes * 8)) - 1) }
}

fn letters(dice: &mut Dice) -> u64 {
    let word = dice.next() ^ dice.next() << 32;
    (word & 0x0f0f_0f0f_0f0f_0f0f) + 0x6161_6161_6161_6161
}

fn rename(e: &mut Entity, dice: &mut Dice, len: usize) {
    let (low, high) = (letters(dice), letters(dice));
    e.name = [kept(low, len), kept(high, len.saturating_sub(8))];
    e.name_len = len as u8;
}

fn spread(dice: &mut Dice, reach: f32) -> f32 {
    ((dice.next() & 0xffff) as i32 - 32768) as f32 * (reach / 32768.0)
}

fn made(dice: &mut Dice) -> Entity {
    let mut e = Entity {
        x: spread(dice, EDGE),
        y: spread(dice, EDGE),
        z: spread(dice, EDGE),
        vx: spread(dice, 60.0),
        vy: spread(dice, 60.0),
        vz: spread(dice, 60.0),
        health: 1000,
        ..Default::default()
    };
    let r = dice.next();
    e.kind = (r % 300) as u16;
    e.team = (r >> 16 & 7) as u16;
    e.flags = if (r >> 20) % 10 < 3 { MOVING } else { 0 };
    if r >> 30 & 3 == 0 {
        e.target = Some(((r >> 32) % COUNT as u64) as u32);
    }
    rename(&mut e, dice, 3 + ((r >> 40) % 14) as usize);
    e
}

fn step(entities: &mut [Entity], dice: &mut Dice) {
    for e in entities.iter_mut() {
        if e.flags & MOVING != 0 {
            e.x += e.vx * DT;
            e.y += e.vy * DT;
            e.z += e.vz * DT;
            if e.x < -EDGE || e.x > EDGE {
                e.vx = -e.vx;
            }
            if e.y < -EDGE || e.y > EDGE {
                e.vy = -e.vy;
            }
            if e.z < -EDGE || e.z > EDGE {
                e.vz = -e.vz;
            }
        }
    }
    for _ in 0..EVENTS {
        let r = dice.next();
        let v = (r >> 20 & 0xff_ffff) as u32;
        let e = &mut entities[(r % COUNT as u64) as usize];
        match r >> 44 {
            0..=5 => e.health = (v % 1001) as u16,
            6..=8 => e.target = if v & 3 == 0 { None } else { Some((v >> 2) % COUNT as u32) },
            9..=11 => e.flags ^= MOVING,
            12..=14 => e.flags ^= 2 << (v % 6),
            _ => rename(e, dice, 3 + (v % 14) as usize),
        }
    }
}

fn quantized(v: f32, scale: f32) -> i32 {
    (v * scale + 0.5).floor() as i32
}

fn quantize(entities: &[Entity], into: &mut [Wire]) {
    for (w, e) in into.iter_mut().zip(entities) {
        *w = Wire {
            x: quantized(e.x, 64.0),
            y: quantized(e.y, 64.0),
            z: quantized(e.z, 64.0),
            vx: quantized(e.vx, 256.0) as i16,
            vy: quantized(e.vy, 256.0) as i16,
            vz: quantized(e.vz, 256.0) as i16,
            health: e.health,
            team: e.team,
            flags: e.flags,
            name_len: e.name_len,
            target: e.target,
            name: e.name,
        };
    }
}

struct Writer {
    bytes: Vec<u8>,
    at: usize,
    bits: u64,
    count: u32,
}

impl Writer {
    fn start(&mut self) {
        self.at = 0;
        self.bits = 0;
        self.count = 0;
    }
    #[inline]
    fn put(&mut self, value: u64, count: u32) {
        self.bits |= value << self.count;
        self.count += count;
        self.bytes[self.at..self.at + 8].copy_from_slice(&self.bits.to_le_bytes());
        self.at += (self.count >> 3) as usize;
        self.bits >>= self.count & 0x38;
        self.count &= 7;
    }
    #[inline]
    fn number(&mut self, value: u32) {
        let mut rest = value;
        while rest >= 16 {
            self.put((rest & 15 | 16) as u64, 5);
            rest >>= 4;
        }
        self.put(rest as u64, 5);
    }
    #[inline]
    fn difference(&mut self, old: i32, new: i32) {
        let d = new.wrapping_sub(old);
        let z = (d << 1 ^ d >> 31) as u32;
        let class = (z >= 64) as u32 + (z >= 1024) as u32 + (z >= 65536) as u32;
        self.put(class as u64 | (z as u64) << 2, WIDTHS[class as usize] + 2);
    }
    fn finish(&self) -> usize {
        self.at + (self.count > 0) as usize
    }
}

fn read_padded(bytes: &[u8], at: usize) -> u64 {
    if let Some(word) = bytes.get(at..at + 8) {
        return u64::from_le_bytes(word.try_into().unwrap());
    }
    let mut word = [0u8; 8];
    if at < bytes.len() {
        word[..bytes.len() - at].copy_from_slice(&bytes[at..]);
    }
    u64::from_le_bytes(word)
}

struct Reader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Reader<'_> {
    fn damaged(&self) -> Damaged {
        Damaged { at: self.at }
    }
    #[inline]
    fn take(&mut self, count: u32) -> Result<u32, Damaged> {
        let end = self.at + count as usize;
        if end > self.bytes.len() * 8 {
            return Err(self.damaged());
        }
        let word = read_padded(self.bytes, self.at >> 3) >> (self.at & 7);
        self.at = end;
        Ok((word & ((1 << count) - 1)) as u32)
    }
    #[inline]
    fn number(&mut self) -> Result<usize, Damaged> {
        let (mut value, mut shift) = (0, 0);
        while shift < 20 {
            let part = self.take(5)?;
            value |= ((part & 15) as usize) << shift;
            if part < 16 {
                return Ok(value);
            }
            shift += 4;
        }
        Err(self.damaged())
    }
    #[inline]
    fn difference(&mut self, old: i32) -> Result<i32, Damaged> {
        let class = self.take(2)?;
        let z = self.take(WIDTHS[class as usize])?;
        Ok(old.wrapping_add((z >> 1) as i32 ^ -((z & 1) as i32)))
    }
}

fn encode(old: &[Wire], new: &[Wire], frame: u32, out: &mut Writer) -> usize {
    out.start();
    out.put(frame as u64, 32);
    out.put(new.len() as u64, 16);
    let mut run = 0;
    for (a, b) in old.iter().zip(new) {
        if a == b {
            run += 1;
            continue;
        }
        out.number(run);
        run = 0;
        let place = a.x != b.x || a.y != b.y || a.z != b.z;
        let speed = a.vx != b.vx || a.vy != b.vy || a.vz != b.vz;
        let health = a.health != b.health;
        let flags = a.flags != b.flags;
        let target = a.target != b.target;
        let name = a.name_len != b.name_len || a.name != b.name;
        out.put(
            place as u64 | (speed as u64) << 1 | (health as u64) << 2 | (flags as u64) << 3 | (target as u64) << 4 | (name as u64) << 5,
            6,
        );
        if place {
            out.difference(a.x, b.x);
            out.difference(a.y, b.y);
            out.difference(a.z, b.z);
        }
        if speed {
            out.put(b.vx as u16 as u64 | (b.vy as u16 as u64) << 16 | (b.vz as u16 as u64) << 32, 48);
        }
        if health {
            out.put(b.health as u64, 10);
        }
        if flags {
            out.put(b.flags as u64, 8);
        }
        if target {
            match b.target {
                Some(t) => out.put(1 | (t as u64) << 1, 16),
                None => out.put(0, 1),
            }
        }
        if name {
            out.put(b.name_len as u64, 5);
            let mut left = b.name_len as u32;
            for word in b.name {
                let first = left.min(4);
                out.put(word & 0xffff_ffff, first * 8);
                left -= first;
                let second = left.min(4);
                out.put(word >> 32, second * 8);
                left -= second;
            }
        }
    }
    if run > 0 {
        out.number(run);
    }
    out.finish()
}

fn decode(bytes: &[u8], old: &[Wire], into: &mut [Wire]) -> Result<u32, Damaged> {
    let mut from = Reader { bytes, at: 0 };
    let frame = from.take(32)?;
    if from.take(16)? as usize != into.len() {
        return Err(from.damaged());
    }
    into.copy_from_slice(old);
    let mut at = 0;
    while at < into.len() {
        at += from.number()?;
        if at == into.len() {
            break;
        }
        if at > into.len() {
            return Err(from.damaged());
        }
        let w = &mut into[at];
        at += 1;
        let mask = from.take(6)?;
        if mask == 0 {
            return Err(from.damaged());
        }
        if mask & 1 != 0 {
            w.x = from.difference(w.x)?;
            w.y = from.difference(w.y)?;
            w.z = from.difference(w.z)?;
        }
        if mask & 2 != 0 {
            w.vx = from.take(16)? as i16;
            w.vy = from.take(16)? as i16;
            w.vz = from.take(16)? as i16;
        }
        if mask & 4 != 0 {
            let health = from.take(10)?;
            if health > 1000 {
                return Err(from.damaged());
            }
            w.health = health as u16;
        }
        if mask & 8 != 0 {
            w.flags = from.take(8)? as u8;
        }
        if mask & 16 != 0 {
            w.target = None;
            if from.take(1)? == 1 {
                let target = from.take(15)?;
                if target as usize >= COUNT {
                    return Err(from.damaged());
                }
                w.target = Some(target);
            }
        }
        if mask & 32 != 0 {
            let len = from.take(5)?;
            if len > 16 {
                return Err(from.damaged());
            }
            w.name_len = len as u8;
            let mut left = len;
            for word in &mut w.name {
                let first = left.min(4);
                let low = from.take(first * 8)?;
                left -= first;
                let second = left.min(4);
                let high = from.take(second * 8)?;
                left -= second;
                *word = low as u64 | (high as u64) << 32;
            }
        }
    }
    if (from.at + 7) >> 3 != bytes.len() || from.take((bytes.len() * 8 - from.at) as u32)? != 0 {
        return Err(from.damaged());
    }
    Ok(frame)
}

struct Pen {
    bytes: Vec<u8>,
    at: usize,
}

impl Pen {
    #[inline]
    fn byte(&mut self, value: u8) {
        self.bytes[self.at] = value;
        self.at += 1;
    }
    #[inline]
    fn word(&mut self, value: u32) {
        self.bytes[self.at..self.at + 4].copy_from_slice(&value.to_le_bytes());
        self.at += 4;
    }
    #[inline]
    fn number(&mut self, value: u32) {
        let mut rest = value;
        while rest >= 128 {
            self.byte(rest as u8 | 128);
            rest >>= 7;
        }
        self.byte(rest as u8);
    }
}

fn save(entities: &[Entity], frame: u32, out: &mut Pen) {
    out.at = 0;
    out.word(MAGIC);
    out.word(frame);
    out.word(entities.len() as u32);
    for e in entities {
        let fast = e.vx != 0.0 || e.vy != 0.0 || e.vz != 0.0;
        out.byte(e.flags);
        out.byte(e.target.is_some() as u8 | (fast as u8) << 1 | e.name_len << 2);
        out.word(e.x.to_bits());
        out.word(e.y.to_bits());
        out.word(e.z.to_bits());
        if fast {
            out.word(e.vx.to_bits());
            out.word(e.vy.to_bits());
            out.word(e.vz.to_bits());
        }
        out.number(e.health as u32);
        out.number(e.kind as u32);
        out.number(e.team as u32);
        if let Some(t) = e.target {
            out.number(t);
        }
        let room = &mut out.bytes[out.at..out.at + 16];
        room[..8].copy_from_slice(&e.name[0].to_le_bytes());
        room[8..].copy_from_slice(&e.name[1].to_le_bytes());
        out.at += e.name_len as usize;
    }
}

struct Loader<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl Loader<'_> {
    fn damaged(&self) -> Damaged {
        Damaged { at: self.at }
    }
    #[inline]
    fn byte(&mut self) -> Result<u8, Damaged> {
        let Some(&value) = self.bytes.get(self.at) else { return Err(self.damaged()) };
        self.at += 1;
        Ok(value)
    }
    #[inline]
    fn word(&mut self) -> Result<u32, Damaged> {
        let Some(part) = self.bytes.get(self.at..self.at + 4) else { return Err(self.damaged()) };
        self.at += 4;
        Ok(u32::from_le_bytes(part.try_into().unwrap()))
    }
    #[inline]
    fn number(&mut self, limit: u32) -> Result<u32, Damaged> {
        let (mut value, mut shift) = (0, 0);
        while shift < 21 {
            let part = self.byte()? as u32;
            value |= (part & 127) << shift;
            if part < 128 {
                if value >= limit {
                    return Err(self.damaged());
                }
                return Ok(value);
            }
            shift += 7;
        }
        Err(self.damaged())
    }
    #[inline]
    fn real(&mut self) -> Result<f32, Damaged> {
        let value = f32::from_bits(self.word()?);
        if !(value.abs() < FAR) {
            return Err(self.damaged());
        }
        Ok(value)
    }
}

fn load(bytes: &[u8], into: &mut [Entity]) -> Result<u32, Damaged> {
    let mut from = Loader { bytes, at: 0 };
    if from.word()? != MAGIC {
        return Err(from.damaged());
    }
    let frame = from.word()?;
    if from.word()? as usize != into.len() {
        return Err(from.damaged());
    }
    for e in into {
        e.flags = from.byte()?;
        let mark = from.byte()?;
        e.x = from.real()?;
        e.y = from.real()?;
        e.z = from.real()?;
        e.vx = 0.0;
        e.vy = 0.0;
        e.vz = 0.0;
        if mark & 2 != 0 {
            e.vx = from.real()?;
            e.vy = from.real()?;
            e.vz = from.real()?;
        }
        e.health = from.number(1001)? as u16;
        e.kind = from.number(65536)? as u16;
        e.team = from.number(65536)? as u16;
        e.target = None;
        if mark & 1 != 0 {
            e.target = Some(from.number(COUNT as u32)?);
        }
        let len = (mark >> 2) as usize;
        if len > 16 || bytes.len() - from.at < len {
            return Err(from.damaged());
        }
        e.name = [kept(read_padded(bytes, from.at), len), kept(read_padded(bytes, from.at + 8), len.saturating_sub(8))];
        e.name_len = len as u8;
        from.at += len;
    }
    if from.at != bytes.len() {
        return Err(from.damaged());
    }
    Ok(frame)
}

fn mixed(sum: u64, value: u64) -> u64 {
    (sum ^ value).wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ sum >> 29
}

fn hashed(wires: &[Wire]) -> u64 {
    let mut sum = 1;
    for w in wires {
        sum = mixed(sum, w.x as u32 as u64 | (w.y as u32 as u64) << 32);
        sum = mixed(sum, w.z as u32 as u64 | (w.vx as u16 as u64) << 32 | (w.vy as u16 as u64) << 48);
        sum = mixed(sum, w.vz as u16 as u64 | (w.health as u64) << 16 | (w.team as u64) << 32 | (w.flags as u64) << 48);
        sum = mixed(sum, w.target.unwrap_or(u32::MAX) as u64 | (w.name_len as u64) << 32);
        sum = mixed(mixed(sum, w.name[0]), w.name[1]);
    }
    sum
}

fn damage(whole: &[u8], into: &mut Vec<u8>, turn: usize, dice: &mut Dice) {
    into.clear();
    let at = (dice.next() % whole.len() as u64) as usize;
    if turn % 4 == 0 {
        into.extend_from_slice(&whole[..at]);
        return;
    }
    into.extend_from_slice(whole);
    into[at] ^= 1 << (dice.next() % 8);
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(12, |a| a.parse().unwrap_or(0));
    let mut dice = Dice(7);
    let mut entities: Vec<Entity> = (0..COUNT).map(|_| made(&mut dice)).collect();
    let mut again = entities.clone();
    let mut first = vec![Wire::default(); COUNT];
    quantize(&entities, &mut first);
    let mut server = [first.clone(), first.clone(), first.clone(), first.clone()];
    let mut client = [first.clone(), first.clone(), first.clone(), first];
    let mut message = Writer { bytes: vec![0; COUNT * 48 + 64], at: 0, bits: 0, count: 0 };
    let mut file = Pen { bytes: vec![0; COUNT * 64 + 64], at: 0 };
    let (mut sent, mut saved, mut sum) = (0, 0, 0);
    let (mut spent, mut worst, mut counted) = (0, 0, 0);
    for f in 0..frames {
        let start = Instant::now();
        step(&mut entities, &mut dice);
        server.rotate_right(1);
        client.rotate_right(1);
        quantize(&entities, &mut server[0]);
        let size = encode(&server[3], &server[0], f as u32, &mut message);
        let [newest, _, _, known] = &mut client;
        let Ok(seen) = decode(&message.bytes[..size], known, newest) else { panic!("message refused") };
        if seen as usize != f || *newest != server[0] {
            panic!("the client sees something else");
        }
        save(&entities, f as u32, &mut file);
        let Ok(loaded) = load(&file.bytes[..file.at], &mut again) else { panic!("file refused") };
        if loaded as usize != f || again != entities {
            panic!("the file holds something else");
        }
        sent += size;
        saved += file.at;
        sum = mixed(sum, message.bytes[size / 2] as u64 | (size as u64) << 8);
        let nanos = start.elapsed().as_nanos() as u64;
        if f > 0 || frames == 1 {
            spent += nanos;
            worst = worst.max(nanos);
            counted += 1;
        }
    }
    println!("sent {sent} saved {saved} {sum:016x} {:016x}", hashed(&client[0]));
    let size = message.finish();
    let mut broken: Vec<u8> = Vec::with_capacity(COUNT * 64 + 64);
    let (mut refused, mut places, mut others) = (0, 0, 0);
    let [_, scratch, _, known] = &mut client;
    for turn in 0..40 {
        damage(&message.bytes[..size], &mut broken, turn, &mut dice);
        match decode(&broken, known, scratch) {
            Ok(frame) => others = mixed(others, hashed(scratch) ^ frame as u64),
            Err(e) => {
                refused += 1;
                places += e.at;
            }
        }
    }
    println!("messages refused {refused} {places} {others:016x}");
    (refused, places, others) = (0, 0, 0);
    for turn in 0..40 {
        damage(&file.bytes[..file.at], &mut broken, turn, &mut dice);
        match load(&broken, &mut again) {
            Ok(frame) => {
                quantize(&again, scratch);
                others = mixed(others, hashed(scratch) ^ frame as u64);
            }
            Err(e) => {
                refused += 1;
                places += e.at;
            }
        }
    }
    println!("files refused {refused} {places} {others:016x}");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", spent / counted.max(1));
    }
}
