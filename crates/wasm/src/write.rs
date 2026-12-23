use crate::code::{Code, Num};

#[derive(Default)]
pub struct Bytes(pub Vec<u8>);

impl Bytes {
    pub fn byte(&mut self, b: u8) {
        self.0.push(b);
    }
    pub fn u32(&mut self, v: u32) {
        self.u64(v as u64);
    }
    pub fn u64(&mut self, mut v: u64) {
        while v >= 0x80 {
            self.0.push(v as u8 | 0x80);
            v >>= 7;
        }
        self.0.push(v as u8);
    }
    pub fn i64(&mut self, mut v: i64) {
        loop {
            let b = v as u8 & 0x7f;
            v >>= 7;
            if v == 0 && b & 0x40 == 0 || v == -1 && b & 0x40 != 0 {
                self.0.push(b);
                return;
            }
            self.0.push(b | 0x80);
        }
    }
    pub fn i32(&mut self, v: i32) {
        self.i64(v as i64);
    }
    pub fn code(&mut self, c: Code) {
        match c.0 >> 16 {
            0 => self.byte(c.0 as u8),
            prefix => {
                self.byte(prefix as u8);
                self.u32(c.0 & 0xffff);
            }
        }
    }
    pub fn constant(&mut self, v: i32) {
        self.byte(0x41);
        self.i32(v);
    }
    pub fn name(&mut self, s: &str) {
        self.u32(s.len() as u32);
        self.0.extend_from_slice(s.as_bytes());
    }
    pub fn nums(&mut self, list: &[Num]) {
        self.u32(list.len() as u32);
        list.iter().for_each(|n| self.byte(*n as u8));
    }
    pub fn section(&mut self, id: u8, body: &Bytes) {
        self.byte(id);
        self.u32(body.0.len() as u32);
        self.0.extend_from_slice(&body.0);
    }
    pub fn custom(&mut self, name: &str, body: &Bytes) {
        let mut whole = Bytes::default();
        whole.name(name);
        whole.0.extend_from_slice(&body.0);
        self.section(0, &whole);
    }
}
