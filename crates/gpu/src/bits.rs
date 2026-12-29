#[derive(Default)]
pub struct Bits {
    out: Vec<u8>,
    now: u64,
    n: u32,
    width: u32,
    open: Vec<(usize, u32)>,
}

const END: u64 = 0;
const ENTER: u64 = 1;
const PLAIN: u64 = 3;
const WHOLE: u32 = 4;

impl Bits {
    pub fn start() -> Bits {
        Bits { out: vec![b'B', b'C', 0xc0, 0xde], width: 2, ..Bits::default() }
    }
    fn put(&mut self, v: u64, n: u32) {
        debug_assert!(n <= 32 && v >> n == 0);
        self.now |= v << self.n;
        self.n += n;
        while self.n >= 8 {
            self.out.push(self.now as u8);
            self.now >>= 8;
            self.n -= 8;
        }
    }
    fn varied(&mut self, mut v: u64, n: u32) {
        let high = 1u64 << (n - 1);
        while v >= high {
            self.put(v & (high - 1) | high, n);
            v >>= n - 1;
        }
        self.put(v, n);
    }
    fn whole(&mut self, v: u64) {
        (0..WHOLE).for_each(|k| self.put(v >> (5 * k) & 31 | ((k + 1 < WHOLE) as u64) << 5, 6));
    }
    fn even(&mut self) {
        if self.n > 0 {
            self.put(0, 8 - self.n);
        }
        self.out.resize(self.out.len().next_multiple_of(4), 0);
    }
    pub fn enter(&mut self, block: u64, width: u32) {
        self.put(ENTER, self.width);
        self.varied(block, 8);
        self.varied(width as u64, 4);
        self.even();
        self.open.push((self.out.len(), self.width));
        self.out.extend([0; 4]);
        self.width = width;
    }
    pub fn leave(&mut self) {
        self.put(END, self.width);
        self.even();
        let (at, width) = self.open.pop().unwrap();
        let words = ((self.out.len() - at - 4) / 4) as u32;
        self.out[at..at + 4].copy_from_slice(&words.to_le_bytes());
        self.width = width;
    }
    pub fn record(&mut self, code: u64, all: &[u64]) {
        self.put(PLAIN, self.width);
        self.varied(code, 6);
        self.varied(all.len() as u64, 6);
        all.iter().for_each(|v| self.varied(*v, 6));
    }
    pub fn record_with_a_place(&mut self, code: u64, first: u64, second: u64) -> u32 {
        self.put(PLAIN, self.width);
        self.varied(code, 6);
        self.varied(2, 6);
        self.varied(first, 6);
        let at = self.out.len() as u32 * 8 + self.n;
        self.whole(second);
        at
    }
    pub fn done(mut self) -> Vec<u8> {
        self.even();
        self.out
    }
}

pub fn whole(v: u32) -> u32 {
    (0..WHOLE).fold(0, |all, k| all | (v >> (5 * k) & 31) << (6 * k))
}

pub fn signed(v: i64) -> u64 {
    if v >= 0 { (v as u64) << 1 } else { ((v.unsigned_abs()) << 1) | 1 }
}
