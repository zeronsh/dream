use std::time::Instant;

const VOICES: usize = 64;
const SOUNDS: usize = 12;
const BLOCK: usize = 512;
const BLOCKS: usize = 8;

struct Dice(u64);

impl Dice {
    fn next(&mut self, below: u32) -> u32 {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as u32 % below
    }

    fn part(&mut self) -> f32 {
        self.next(4096) as i32 as f32 / 4096.0
    }
}

#[derive(Default)]
struct Filter {
    b0: f32,
    b1: f32,
    b2: f32,
    a1: f32,
    a2: f32,
    z1: f32,
    z2: f32,
}

impl Filter {
    fn tune(&mut self, cutoff: f32, sharpness: f32) {
        let x = 3.1415927 * cutoff;
        let k = x + x * x * x / 3.0;
        let norm = 1.0 / (1.0 + k / sharpness + k * k);
        self.b0 = k * k * norm;
        self.b1 = 2.0 * self.b0;
        self.b2 = self.b0;
        self.a1 = 2.0 * (k * k - 1.0) * norm;
        self.a2 = (1.0 - k / sharpness + k * k) * norm;
    }

    fn run(&mut self, xs: &mut [f32]) {
        let Filter { b0, b1, b2, a1, a2, mut z1, mut z2 } = *self;
        for out in xs {
            let x = *out;
            let y = b0 * x + z1;
            z1 = b1 * x - a1 * y + z2;
            z2 = b2 * x - a2 * y;
            *out = y;
        }
        self.z1 = z1;
        self.z2 = z2;
    }
}

struct Voice {
    sound: usize,
    at: u64,
    step: u64,
    smooth: bool,
    left: f32,
    right: f32,
    filter: Filter,
}

struct Mixer {
    sounds: Vec<Vec<i16>>,
    voices: Vec<Voice>,
    dry: [f32; BLOCK],
    left: [f32; BLOCK],
    right: [f32; BLOCK],
    out: [i16; 2 * BLOCK],
    dice: Dice,
}

#[inline]
fn part_of(at: u64) -> f32 {
    (at as u32 >> 1) as i32 as f32 * 0.0000000004656612873077393
}

fn linear(sound: &[i16], out: &mut [f32], start: u64, step: u64) {
    let mut at = start;
    for x in out {
        let k = (at >> 32) as usize;
        let t = part_of(at);
        let (a, b) = (sound[k + 1] as f32, sound[k + 2] as f32);
        *x = a + t * (b - a);
        at = at.wrapping_add(step);
    }
}

fn cubic(sound: &[i16], out: &mut [f32], start: u64, step: u64) {
    let mut at = start;
    for x in out {
        let k = (at >> 32) as usize;
        let t = part_of(at);
        let near: &[i16; 4] = sound[k..k + 4].try_into().unwrap();
        let [a, b, c, d] = near.map(|s| s as f32);
        let c1 = 0.5 * (c - a);
        let c2 = a - 2.5 * b + 2.0 * c - 0.5 * d;
        let c3 = 0.5 * (d - a) + 1.5 * (b - c);
        *x = ((c3 * t + c2) * t + c1) * t + b;
        at = at.wrapping_add(step);
    }
}

fn add_scaled(out: &mut [f32], xs: &[f32], from: f32, to: f32) {
    let step = (to - from) / BLOCK as f32;
    for (i, (out, x)) in out.iter_mut().zip(xs).enumerate() {
        *out += x * (from + step * i as i32 as f32);
    }
}

#[inline]
fn limit(x: f32) -> f32 {
    let x = x.min(3.0).max(-3.0);
    x * (27.0 + x * x) / (27.0 + 9.0 * x * x)
}

impl Mixer {
    fn new() -> Mixer {
        let mut dice = Dice(5);
        let mut sounds = Vec::new();
        for _ in 0..SOUNDS {
            let len = dice.next(40000) as usize + 3000;
            let mut sound: Vec<i16> = Vec::with_capacity(len + 3);
            let mut level = 0i32;
            for _ in 0..len {
                level = (level * 15 + (dice.next(65536) as i32 - 32768)) / 16;
                sound.push(level as i16);
            }
            sound.extend_from_within(0..3);
            sounds.push(sound);
        }
        let mut voices = Vec::new();
        for i in 0..VOICES {
            voices.push(Voice {
                sound: dice.next(SOUNDS as u32) as usize,
                at: (dice.next(3000) as u64) << 32,
                step: (1u64 << 31) + ((dice.next(1 << 20) as u64) << 13),
                smooth: i % 2 == 1,
                left: 0.0,
                right: 0.0,
                filter: Filter { b0: 1.0, ..Filter::default() },
            });
        }
        Mixer { sounds, voices, dry: [0.0; BLOCK], left: [0.0; BLOCK], right: [0.0; BLOCK], out: [0; 2 * BLOCK], dice }
    }

    fn block(&mut self) {
        self.left.fill(0.0);
        self.right.fill(0.0);
        for voice in &mut self.voices {
            let volume = self.dice.part() * 0.00002;
            let pan = self.dice.part();
            let cutoff = 0.01 + 0.2 * self.dice.part();
            voice.filter.tune(cutoff, 0.7 + self.dice.part());
            let sound = &self.sounds[voice.sound][..];
            let end = ((sound.len() - 3) as u64) << 32;
            let mut done = 0;
            while done < BLOCK {
                let left = (end - voice.at + voice.step - 1) / voice.step;
                let count = (left as usize).min(BLOCK - done);
                let part = &mut self.dry[done..done + count];
                if voice.smooth {
                    cubic(sound, part, voice.at, voice.step);
                } else {
                    linear(sound, part, voice.at, voice.step);
                }
                voice.at += count as u64 * voice.step;
                if voice.at >= end {
                    voice.at -= end;
                }
                done += count;
            }
            voice.filter.run(&mut self.dry);
            let (left, right) = (volume * (1.0 - pan).sqrt(), volume * pan.sqrt());
            add_scaled(&mut self.left, &self.dry, voice.left, left);
            add_scaled(&mut self.right, &self.dry, voice.right, right);
            voice.left = left;
            voice.right = right;
        }
        for (out, (left, right)) in self.out.as_chunks_mut::<2>().0.iter_mut().zip(self.left.iter().zip(&self.right)) {
            out[0] = (limit(*left) * 32767.0) as i16;
            out[1] = (limit(*right) * 32767.0) as i16;
        }
    }
}

fn digest(xs: &[i16]) -> u32 {
    xs.iter().enumerate().fold(0u32, |sum, (i, &x)| sum.wrapping_add((x as i32 as u32).wrapping_mul(i as u32 | 1)))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let frames: usize = args.get(1).map_or(30, |a| a.parse().unwrap_or(0));
    let mut mixer = Mixer::new();
    let (mut total, mut worst) = (0u64, 0u64);
    let mut sum = 0u64;
    for frame in 0..frames {
        let before = Instant::now();
        for _ in 0..BLOCKS {
            mixer.block();
            sum = (sum ^ digest(&mixer.out) as u64).wrapping_mul(0x100000001b3);
        }
        let spent = before.elapsed().as_nanos() as u64;
        if frame > 0 || frames == 1 {
            total += spent;
            worst = worst.max(spent);
        }
    }
    println!("{} {} {}", sum, mixer.out[0], mixer.out[1023]);
    if args.len() > 2 {
        eprintln!("frames {} mean {} worst {}", frames, total / (frames as u64).saturating_sub(1).max(1), worst);
    }
}
