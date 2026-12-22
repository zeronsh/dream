#![allow(dead_code)]

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Point {
    pub x: f32,
    pub y: f32,
    pub z: f32,
    pub m: f32,
}

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Particle {
    pub x: f64,
    pub y: f64,
    pub z: f64,
    pub vx: f64,
    pub vy: f64,
    pub vz: f64,
}

pub type Mat4 = [[f32; 4]; 4];

pub struct Data {
    pub n: usize,
    pub side: usize,
    pub f1: Vec<f32>,
    pub f2: Vec<f32>,
    pub f3: Vec<f32>,
    pub d1: Vec<f64>,
    pub d2: Vec<f64>,
    pub d3: Vec<f64>,
    pub i1: Vec<i32>,
    pub i2: Vec<i32>,
    pub i3: Vec<i32>,
    pub sorted: Vec<i32>,
    pub mingled: Vec<i32>,
    pub u1: Vec<u32>,
    pub u2: Vec<u32>,
    pub s1: Vec<i16>,
    pub s2: Vec<i16>,
    pub s3: Vec<i16>,
    pub b1: Vec<u8>,
    pub b2: Vec<u8>,
    pub b3: Vec<u8>,
    pub text: Vec<u8>,
    pub w1: Vec<u64>,
    pub w2: Vec<u64>,
    pub w3: Vec<u64>,
    pub points: Vec<Point>,
    pub particles: Vec<Particle>,
    pub m1: Vec<Mat4>,
    pub m2: Vec<Mat4>,
    pub m3: Vec<Mat4>,
    pub v1: Vec<[f32; 3]>,
    pub v2: Vec<[f32; 3]>,
}

fn draw(s: &mut u64) -> u64 {
    *s ^= *s << 13;
    *s ^= *s >> 7;
    *s ^= *s << 17;
    *s >> 20
}

#[inline(never)]
pub fn make(n: usize) -> Data {
    let mut side = 0;
    while (side + 1) * (side + 1) <= n {
        side += 1;
    }
    let mut d = Data {
        n,
        side,
        f1: vec![0.0; n],
        f2: vec![0.0; n],
        f3: vec![0.0; n],
        d1: vec![0.0; n],
        d2: vec![0.0; n],
        d3: vec![0.0; n],
        i1: vec![0; n],
        i2: vec![0; n],
        i3: vec![0; n],
        sorted: vec![0; n],
        mingled: vec![0; n * 32],
        u1: vec![0; n],
        u2: vec![0; n],
        s1: vec![0; n],
        s2: vec![0; n],
        s3: vec![0; n],
        b1: vec![0; n],
        b2: vec![0; n],
        b3: vec![0; n * 2],
        text: vec![0; n],
        w1: vec![0; n],
        w2: vec![0; n],
        w3: vec![0; n],
        points: vec![Point { x: 0.0, y: 0.0, z: 0.0, m: 0.0 }; n],
        particles: vec![Particle { x: 0.0, y: 0.0, z: 0.0, vx: 0.0, vy: 0.0, vz: 0.0 }; n],
        m1: vec![[[0.0; 4]; 4]; n / 16],
        m2: vec![[[0.0; 4]; 4]; n / 16],
        m3: vec![[[0.0; 4]; 4]; n / 16],
        v1: vec![[0.0; 3]; n / 3],
        v2: vec![[0.0; 3]; n / 3],
    };
    let letters = b"the quick brown fox, jumps 0123 456789\nover A LAZY Dog; {x: 1.5}";
    let mut s = 88172645463325252u64;
    let mut last = 0;
    for i in 0..n {
        d.f1[i] = (draw(&mut s) % 1024) as f32 / 8.0;
        d.f2[i] = (draw(&mut s) % 1024) as f32 / 16.0;
        d.d1[i] = (draw(&mut s) % 1024) as f64 / 8.0;
        d.d2[i] = (draw(&mut s) % 1024) as f64 / 16.0;
        d.i1[i] = (draw(&mut s) % 65536) as i32 - 32768;
        d.i2[i] = (draw(&mut s) % 65536) as i32 - 32768;
        last += (draw(&mut s) % 4) as i32;
        d.sorted[i] = last;
        d.u1[i] = (draw(&mut s) % n as u64) as u32;
        d.u2[i] = draw(&mut s) as u32;
        d.s1[i] = draw(&mut s) as i16;
        d.s2[i] = draw(&mut s) as i16;
        d.b1[i] = draw(&mut s) as u8;
        d.b2[i] = draw(&mut s) as u8;
        d.text[i] = letters[(draw(&mut s) % 64) as usize];
        d.w1[i] = draw(&mut s).wrapping_mul(0x9e3779b97f4a7c15);
        d.w2[i] = draw(&mut s).wrapping_mul(0x9e3779b97f4a7c15);
        d.points[i] = Point { x: d.f1[i], y: d.f2[i], z: i as f32, m: 1.0 };
        d.particles[i] = Particle { x: d.d1[i], y: d.d2[i], z: i as f64, vx: 1.0, vy: 0.5, vz: 0.25 };
    }
    last = 0;
    for i in 0..n * 32 {
        if i == n * 16 {
            last = 0;
        }
        last += (draw(&mut s) % 4) as i32;
        d.mingled[i] = last;
    }
    for i in 0..n / 16 * 16 {
        d.m1[i / 16][i / 4 % 4][i % 4] = d.f1[i];
        d.m2[i / 16][i / 4 % 4][i % 4] = d.f2[i];
    }
    for i in 0..n / 3 * 3 {
        d.v1[i / 3][i % 3] = d.f1[i];
    }
    d
}

#[inline(never)]
pub fn touch(d: &mut Data, r: usize) {
    let i = r % d.n;
    d.f1[i] = (r % 100) as f32;
    d.d1[i] = (r % 100) as f64;
    d.i1[i] = (r % 1000) as i32;
    d.u1[i] = (r * 7 % d.n) as u32;
    d.u2[i] ^= r as u32;
    d.s1[i] = r as i16;
    d.b1[i] ^= r as u8;
    d.text[i] = 97 + (r % 26) as u8;
    d.w1[i] ^= r as u64;
    d.points[i].x = (r % 100) as f32;
    d.m1[r % (d.n / 16)][1][2] = (r % 100) as f32;
    d.v1[r % (d.n / 3)][1] = (r % 100) as f32;
}

pub fn mix(h: u64, x: u64) -> u64 {
    (h ^ x).wrapping_mul(0x100000001b3)
}

#[inline(never)]
pub fn digest(d: &Data) -> u64 {
    let mut h = 0;
    for i in 0..d.n {
        h = mix(h, d.f3[i].to_bits() as u64);
        h = mix(h, d.d3[i].to_bits());
        h = mix(h, d.i3[i] as u32 as u64);
        h = mix(h, d.s3[i] as u16 as u64);
        h = mix(h, d.b3[i] as u64);
        h = mix(h, d.b3[i + d.n] as u64);
        h = mix(h, d.w3[i]);
        h = mix(h, d.points[i].x.to_bits() as u64);
        h = mix(h, d.points[i].m.to_bits() as u64);
        h = mix(h, d.particles[i].x.to_bits());
        h = mix(h, d.particles[i].vz.to_bits());
    }
    for i in 0..d.n / 16 * 16 {
        h = mix(h, d.m3[i / 16][i / 4 % 4][i % 4].to_bits() as u64);
    }
    for i in 0..d.n / 3 * 3 {
        h = mix(h, d.v2[i / 3][i % 3].to_bits() as u64);
    }
    h
}

#[macro_export]
macro_rules! cases {
    ($d:ident, $n:ident, $side:ident, $r:ident; $($kind:ident $name:literal $body:expr;)*) => {
        fn main() {
            let args: Vec<String> = std::env::args().collect();
            let reps: usize = args[2].parse().unwrap();
            let $n: usize = args[3].parse().unwrap();
            let mut $d = common::make($n);
            let $side = $d.side;
            let _ = $side;
            let mut acc = 0u64;
            match args[1].as_str() {
                $($name => for $r in 0..reps {
                    cases!(@ $kind acc $body);
                    common::touch(&mut $d, $r);
                },)*
                "none" => for r in 0..reps { common::touch(&mut $d, r) },
                _ => {}
            }
            println!("{:016x}", common::mix(acc, common::digest(&$d)));
        }
    };
    (@ value $acc:ident $body:expr) => { $acc = common::mix($acc, $body as u64) };
    (@ effect $acc:ident $body:expr) => { $body };
}
