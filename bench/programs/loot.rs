use std::collections::HashMap;
use std::fmt::Write;
use std::time::Instant;

const OWNERS: usize = 600;
const EVENTS: usize = 6000;
const SHOWN: usize = 40;
const PILES: usize = 4096;

const MADE_OF: [&str; 8] = ["wooden", "rusty", "iron", "steel", "silver", "golden", "dragonbone", "glass"];
const THINGS: [&str; 12] = ["sword", "axe", "bow", "shield", "helmet", "ring", "potion", "arrow", "lantern", "rope", "key", "spellbook"];
const OF: [&str; 6] = ["", " of haste", " of the bear", " of frost", " of embers", " of the moon"];
const RARITIES: [&str; 4] = ["common", "fine", "rare", "fabled"];

struct Dice(u64);
impl Dice {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        self.0 >> 24
    }
}

struct Kind {
    name: String,
    rarity: u8,
    weight: u32,
    value: u32,
    most: u32,
}

struct Kinds {
    all: Vec<Kind>,
    by_name: HashMap<String, u32>,
}

impl Kinds {
    fn read(text: &str) -> Kinds {
        let mut kinds = Kinds { all: vec![], by_name: HashMap::new() };
        for line in text.lines() {
            let mut parts = line.splitn(5, ';');
            let mut part = || parts.next().unwrap();
            let (name, rarity) = (part(), part());
            let kind = Kind {
                name: name.to_string(),
                rarity: RARITIES.iter().position(|r| *r == rarity).unwrap() as u8,
                weight: part().parse().unwrap(),
                value: part().parse().unwrap(),
                most: part().parse().unwrap(),
            };
            kinds.by_name.insert(name.to_string(), kinds.all.len() as u32);
            kinds.all.push(kind);
        }
        kinds
    }
}

#[derive(Default)]
struct Owner {
    held: HashMap<u32, u32>,
    weight: u32,
    gold: u64,
}

fn name_of(k: usize, to: &mut String) {
    let (of, k) = (k % OF.len(), k / OF.len());
    let (thing, made) = (k % THINGS.len(), k / THINGS.len() % MADE_OF.len());
    to.push_str(MADE_OF[made]);
    to.push(' ');
    to.push_str(THINGS[thing]);
    to.push_str(OF[of]);
}

fn described(dice: &mut Dice) -> String {
    let mut text = String::new();
    for k in 0..MADE_OF.len() * THINGS.len() * OF.len() {
        let r = dice.next();
        name_of(k, &mut text);
        let rarity = [0, 0, 0, 0, 1, 1, 2, 3][(r & 7) as usize];
        let most = if matches!(k / OF.len() % THINGS.len(), 6 | 7) { 99 } else { 1 + (r >> 8 & 3) };
        writeln!(text, ";{};{};{};{most}", RARITIES[rarity], 1 + (r >> 16) % 40, (rarity + 1) * (5 + (r >> 24) as usize % 200)).unwrap();
    }
    text
}

fn picked_up(owner: &mut Owner, kinds: &Kinds, text: &str) -> u64 {
    let mut left = 0;
    for part in text.split(", ") {
        let Some((count, name)) = part.split_once(' ') else { continue };
        let (Ok(count), Some(&id)) = (count.parse::<u32>(), kinds.by_name.get(name)) else { continue };
        let kind = &kinds.all[id as usize];
        let held = owner.held.entry(id).or_insert(0);
        let taken = count.min(kind.most.saturating_sub(*held));
        *held += taken;
        owner.weight += taken * kind.weight;
        left += (count - taken) as u64;
    }
    left
}

fn sold(owner: &mut Owner, kinds: &Kinds, limit: u32) {
    let (mut gold, mut weight) = (0, 0);
    owner.held.retain(|id, count| {
        let kind = &kinds.all[*id as usize];
        let goes = *count == 0 || kind.value < limit;
        if goes {
            gold += *count as u64 * kind.value as u64;
            weight += *count * kind.weight;
        }
        !goes
    });
    owner.gold += gold;
    owner.weight -= weight;
}

fn forged(owner: &mut Owner, kinds: &Kinds, a: u32, b: u32, made: u32) -> bool {
    let (Some(x), Some(y)) = (owner.held.get(&a), owner.held.get(&b)) else { return false };
    if a == b || *x == 0 || *y == 0 {
        return false;
    }
    for id in [a, b] {
        *owner.held.get_mut(&id).unwrap() -= 1;
        owner.weight -= kinds.all[id as usize].weight;
    }
    *owner.held.entry(made).or_insert(0) += 1;
    owner.weight += kinds.all[made as usize].weight;
    true
}

fn shown(owner: &Owner, kinds: &Kinds, page: &mut String) {
    let mut rows: Vec<(u32, u32)> = owner.held.iter().filter(|(_, count)| **count > 0).map(|(id, count)| (*id, *count)).collect();
    rows.sort_by(|a, b| {
        let (x, y) = (&kinds.all[a.0 as usize], &kinds.all[b.0 as usize]);
        y.rarity.cmp(&x.rarity).then_with(|| x.name.cmp(&y.name))
    });
    writeln!(page, "{} gold, {} stones", owner.gold, owner.weight).unwrap();
    for (id, count) in rows {
        let kind = &kinds.all[id as usize];
        writeln!(page, "{count} x {} [{}] {}", kind.name, RARITIES[kind.rarity as usize], kind.value * count).unwrap();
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

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(60, |a| a.parse().unwrap());
    let mut dice = Dice(5);
    let text = described(&mut dice);
    let kinds = Kinds::read(&text);
    let count = kinds.all.len() as u64;
    let mut piles: Vec<String> = Vec::with_capacity(PILES);
    for _ in 0..PILES {
        let mut pile = String::new();
        for k in 0..1 + dice.next() % 4 {
            if k > 0 {
                pile.push_str(", ");
            }
            write!(pile, "{} ", 1 + dice.next() % 5).unwrap();
            name_of((dice.next() % count) as usize, &mut pile);
        }
        piles.push(pile);
    }
    let mut owners: Vec<Owner> = (0..OWNERS).map(|_| Owner::default()).collect();
    let mut page = String::new();
    let (mut sum, mut left, mut made, mut letters) = (0u64, 0u64, 0u64, 0usize);
    let (mut spent, mut worst, mut counted) = (0u64, 0u64, 0u64);
    for f in 0..frames {
        let start = Instant::now();
        for _ in 0..EVENTS {
            let r = dice.next();
            let owner = &mut owners[(r % OWNERS as u64) as usize];
            match r >> 12 & 31 {
                0 => sold(owner, &kinds, (r >> 20 & 255) as u32),
                1..=8 => {
                    let id = |at: u64| ((r >> at) % count) as u32;
                    made += forged(owner, &kinds, id(17), id(21), id(25)) as u64;
                }
                _ => left += picked_up(owner, &kinds, &piles[(r >> 17) as usize % PILES]),
            }
        }
        page.clear();
        for k in 0..SHOWN {
            shown(&owners[(f * SHOWN + k) % OWNERS], &kinds, &mut page);
        }
        letters += page.len();
        sum = mixed(sum, hashed(page.as_bytes()));
        let nanos = start.elapsed().as_nanos() as u64;
        if f > 0 || frames == 1 {
            spent += nanos;
            worst = worst.max(nanos);
            counted += 1;
        }
    }
    let gold: u64 = owners.iter().map(|o| o.gold).sum();
    println!("{letters} letters {sum:016x}, {left} left, {made} made, {gold} gold");
    if args.len() > 2 {
        eprintln!("frames {frames} mean {} worst {worst}", spent / counted.max(1));
    }
}
