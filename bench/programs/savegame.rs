use std::fmt::Write;
use std::fs::File;
use std::os::unix::fs::FileExt;
use std::time::Instant;

const HEROES: usize = 2500;
const EVENTS: usize = 300;
const SOUNDS: [&str; 16] = ["ka", "lo", "mi", "ter", "ran", "su", "vel", "o", "den", "pha", "ri", "quo", "ax", "ne", "bur", "yl"];
const QUESTS: [&str; 5] = ["wolves", "the-lost-ring", "harvest", "old-mine", "lighthouse"];

#[derive(PartialEq, Clone, Copy)]
struct Quest {
    which: u32,
    stage: u32,
    is_done: bool,
}

#[derive(PartialEq, Clone, Copy)]
struct Item {
    kind: u32,
    count: u32,
}

#[derive(PartialEq, Default)]
struct Hero {
    name: String,
    level: u32,
    at: [f32; 3],
    health: u32,
    most: u32,
    gold: i64,
    items: Vec<Item>,
    quests: Vec<Quest>,
}

struct Bad {
    line: usize,
}

struct Dice(u64);
impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 24
    }
    fn place(&mut self) -> f32 {
        ((self.next() & 0xffff) as i32 - 32768) as f32 * 0.125
    }
}

fn made(dice: &mut Dice) -> Hero {
    let r = dice.next();
    let mut name = String::new();
    for k in 0..2 + r % 3 {
        name.push_str(SOUNDS[(r >> (4 + k * 4) & 15) as usize]);
    }
    let mut hero = Hero {
        name,
        level: 1 + (r >> 20) as u32 % 60,
        at: [dice.place(), dice.place(), dice.place()],
        health: 100,
        most: 100 + (r >> 28) as u32 % 400,
        gold: ((r >> 8) % 200000) as i64 - 1000,
        items: vec![],
        quests: vec![],
    };
    for _ in 0..dice.next() % 12 {
        let i = dice.next();
        hero.items.push(Item { kind: (i % 500) as u32, count: 1 + (i >> 12 & 63) as u32 });
    }
    for _ in 0..dice.next() % 4 {
        let q = dice.next();
        hero.quests.push(Quest { which: (q % 5) as u32, stage: (q >> 8 & 15) as u32, is_done: q >> 13 & 3 == 0 });
    }
    hero
}

fn write(heroes: &[Hero], to: &mut String) {
    writeln!(to, "heroes = {}", heroes.len()).unwrap();
    for (id, h) in heroes.iter().enumerate() {
        write!(to, "\n[hero {id}]\nname = {}\nlevel = {}\nat = {:.3} {:.3} {:.3}\nhealth = {}/{}\ngold = {}\nitems =", h.name, h.level, h.at[0], h.at[1], h.at[2], h.health, h.most, h.gold).unwrap();
        for i in &h.items {
            write!(to, " {}:{}", i.kind, i.count).unwrap();
        }
        to.push('\n');
        for q in &h.quests {
            writeln!(to, "quest = {} {} {}", QUESTS[q.which as usize], q.stage, if q.is_done { "done" } else { "open" }).unwrap();
        }
    }
}

fn read_line(heroes: &mut Vec<Hero>, line: &str) -> Option<()> {
    if line.is_empty() {
        return Some(());
    }
    if line.starts_with("[hero ") {
        let id: usize = line[6..].strip_suffix(']')?.parse().ok()?;
        if id != heroes.len() {
            return None;
        }
        heroes.push(Hero::default());
        return Some(());
    }
    let (key, value) = line.split_once('=')?;
    let (key, value) = (key.trim(), value.trim());
    if key == "heroes" {
        heroes.reserve(value.parse().ok()?);
        return Some(());
    }
    let h = heroes.last_mut()?;
    match key {
        "name" => h.name = value.to_string(),
        "level" => h.level = value.parse().ok()?,
        "gold" => h.gold = value.parse().ok()?,
        "at" => {
            let mut parts = value.splitn(3, ' ');
            for at in &mut h.at {
                *at = parts.next()?.parse().ok()?;
            }
        }
        "health" => {
            let (now, most) = value.split_once('/')?;
            h.health = now.parse().ok()?;
            h.most = most.parse().ok()?;
        }
        "items" => {
            for part in value.split_whitespace() {
                let (kind, count) = part.split_once(':')?;
                h.items.push(Item { kind: kind.parse().ok()?, count: count.parse().ok()? });
            }
        }
        "quest" => {
            let mut parts = value.splitn(3, ' ');
            let (name, stage, end) = (parts.next()?, parts.next()?, parts.next()?);
            let which = QUESTS.iter().position(|q| *q == name)? as u32;
            h.quests.push(Quest { which, stage: stage.parse().ok()?, is_done: end == "done" });
        }
        _ => return None,
    }
    Some(())
}

fn read(text: &str) -> Result<Vec<Hero>, Bad> {
    let mut heroes = vec![];
    for (line, words) in text.lines().enumerate() {
        read_line(&mut heroes, words).ok_or(Bad { line })?;
    }
    Ok(heroes)
}

fn live(heroes: &mut [Hero], dice: &mut Dice) {
    for _ in 0..EVENTS {
        let r = dice.next();
        let h = &mut heroes[(r % HEROES as u64) as usize];
        match r >> 12 & 7 {
            0..=2 => h.at = [dice.place(), dice.place(), dice.place()],
            3 => h.health = (r >> 16) as u32 % (h.most + 1),
            4 => h.gold += (r >> 16 & 1023) as i64 - 400,
            5 => h.level += 1,
            6 => {
                if h.items.len() > 12 {
                    h.items.clear();
                }
                h.items.push(Item { kind: (r >> 16) as u32 % 500, count: 1 });
            }
            _ => {
                for q in &mut h.quests {
                    q.stage += 1;
                    q.is_done = q.stage > 12;
                }
            }
        }
    }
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

fn keep(file: &File, text: &str, again: &mut Vec<u8>) -> std::io::Result<()> {
    file.write_all_at(text.as_bytes(), 0)?;
    file.set_len(text.len() as u64)?;
    again.resize(file.metadata()?.len() as usize, 0);
    file.read_exact_at(again, 0)
}

fn main() -> std::io::Result<()> {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(40, |a| a.parse().unwrap());
    let mut dice = Dice(17);
    let mut heroes: Vec<Hero> = (0..HEROES).map(|_| made(&mut dice)).collect();
    let path = std::env::temp_dir().join(format!("savegame-{}", std::process::id()));
    let file = File::options().read(true).write(true).create_new(true).open(&path)?;
    std::fs::remove_file(&path)?;
    let (mut text, mut again) = (String::new(), vec![]);
    let (mut sum, mut letters) = (0u64, 0usize);
    let (mut spent, mut worst, mut counted) = (0u64, 0u64, 0u64);
    for f in 0..frames {
        let start = Instant::now();
        live(&mut heroes, &mut dice);
        text.clear();
        write(&heroes, &mut text);
        keep(&file, &text, &mut again)?;
        let words = str::from_utf8(&again).expect("not a text");
        let back = read(words).unwrap_or_else(|e| panic!("line {}", e.line));
        assert!(back == heroes, "something else came back");
        drop(back);
        letters += text.len();
        sum = mixed(sum, hashed(&again));
        let nanos = start.elapsed().as_nanos() as u64;
        if f > 0 || frames == 1 {
            spent += nanos;
            worst = worst.max(nanos);
            counted += 1;
        }
    }
    let mut refused = 0;
    for _ in 0..64 {
        let at = (dice.next() % again.len() as u64) as usize;
        let was = again[at];
        again[at] = b'=';
        if let Err(bad) = read(str::from_utf8(&again).unwrap_or("")) {
            refused += 1;
            sum = mixed(sum, bad.line as u64);
        }
        again[at] = was;
    }
    println!("{letters} letters {refused} refused {sum:016x}");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", spent / counted.max(1));
    }
    Ok(())
}
