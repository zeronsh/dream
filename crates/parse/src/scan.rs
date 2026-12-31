use dream_ast::token::{KEYWORD_COUNT, TokenKind};
use dream_base::Symbol;
use dream_base::alloc::apart;
use dream_base::hash::hash_bytes;
use dream_base::wide::{Bytes, LANES};
use std::cell::Cell;

pub const PAD: usize = 64;
const SHORT_BITS: u32 = 12;
const LONG_BITS: u32 = 9;
const SMALL_BITS: u32 = 5;
const SMALL_TEXT: usize = 4096;

#[derive(Clone, Copy)]
struct Short {
    lo: u64,
    hi: u64,
    sym: Symbol,
    kind: TokenKind,
}
pub struct Cache {
    short: Box<[Short]>,
    long: Box<[(u64, Symbol)]>,
    fewer: u32,
    names: usize,
}

thread_local!(static CACHE: Cell<Option<Box<Cache>>> = const { Cell::new(None) });
thread_local!(static BUFFER: Cell<Vec<u8>> = const { Cell::new(Vec::new()) });

pub fn kind_of(text: &[u8], sym: Symbol) -> TokenKind {
    if text.first().is_none_or(|c| !c.is_ascii_digit()) {
        return if sym.0 < KEYWORD_COUNT { TokenKind::keyword(sym).unwrap() } else { TokenKind::Ident };
    }
    let radix = text.len() > 1 && text[0] == b'0' && matches!(text[1], b'x' | b'b' | b'o');
    let digits = text.iter().take_while(|c| c.is_ascii_digit() || **c == b'_').count();
    let exponent = matches!(text.get(digits), Some(b'e' | b'E')) && text.get(digits + 1).is_some_and(|c| c.is_ascii_digit());
    if !radix && (exponent || matches!(&text[digits..], b"f16" | b"f32" | b"f64")) { TokenKind::Float } else { TokenKind::Int }
}

impl Cache {
    pub fn take(text: usize) -> Box<Cache> {
        let names = dream_base::symbol::table();
        let mut cache = CACHE.take().filter(|c| c.names == names).unwrap_or_else(|| Cache::new(names));
        cache.fewer = if text < SMALL_TEXT { SMALL_BITS } else { 0 };
        cache
    }
    fn new(names: usize) -> Box<Cache> {
        apart(|| {
            let empty = Short { lo: 0, hi: 0, sym: dream_base::sym::EMPTY, kind: TokenKind::Ident };
            let mut cache = unsafe { Cache { short: Box::new_zeroed_slice(1 << SHORT_BITS).assume_init(), long: Box::new_zeroed_slice(1 << LONG_BITS).assume_init(), fewer: 0, names } };
            (cache.short[0], cache.long[0]) = (empty, (0, dream_base::sym::EMPTY));
            Box::new(cache)
        })
    }
    pub fn forget() {
        CACHE.set(None);
    }
    pub fn give_back(self: Box<Cache>) {
        CACHE.set(Some(self));
    }

    #[inline]
    pub unsafe fn short(&mut self, at: *const u8, len: usize) -> (Symbol, TokenKind) {
        unsafe {
            let (lo, hi) = Bytes::load_first(at, len).halves();
            let h = (lo ^ hi.rotate_left(29)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            let e = self.short.get_unchecked_mut((h >> (64 - SHORT_BITS + self.fewer)) as usize);
            if e.lo == lo && e.hi == hi {
                return (e.sym, e.kind);
            }
            miss(e, lo, hi, std::slice::from_raw_parts(at, len))
        }
    }
    pub fn long(&mut self, s: &str) -> Symbol {
        let h = hash_bytes(s.as_bytes());
        let e = &mut self.long[(h >> (64 - LONG_BITS + self.fewer)) as usize];
        if e.0 == h && e.1.as_str() == s {
            return e.1;
        }
        *e = (h, Symbol::intern(s));
        e.1
    }
    pub fn any(&mut self, s: &str) -> Symbol {
        let mut b = [0u8; 16];
        if s.len() > 16 || s.as_bytes().contains(&0) {
            return self.long(s);
        }
        b[..s.len()].copy_from_slice(s.as_bytes());
        unsafe { self.short(b.as_ptr(), s.len()).0 }
    }
}
#[cold]
#[inline(never)]
fn miss(e: &mut Short, lo: u64, hi: u64, text: &[u8]) -> (Symbol, TokenKind) {
    let sym = Symbol::intern(unsafe { std::str::from_utf8_unchecked(text) });
    *e = Short { lo, hi, sym, kind: kind_of(text, sym) };
    (sym, e.kind)
}

pub fn padded(src: &str) -> Vec<u8> {
    let mut b = BUFFER.take();
    b.clear();
    if b.capacity() < src.len() + PAD {
        apart(|| b.reserve(src.len() + PAD));
    }
    b.extend_from_slice(src.as_bytes());
    b.extend_from_slice(&[0; PAD]);
    b
}
pub fn empty() -> Vec<u8> {
    let mut b = BUFFER.take();
    b.clear();
    b
}
pub fn recycle(mut b: Vec<u8>) {
    if b.capacity() <= 16 << 20 {
        dream_ast::leave_images(&mut b);
        BUFFER.set(b);
    }
}

#[inline]
pub unsafe fn word_len(at: *const u8) -> usize {
    let v = unsafe { Bytes::load(at) };
    let (letter, digit) = (v.or_each(0x20).between(b'a', 26), v.between(b'0', 10));
    letter.or(digit).or(v.equal(b'_')).lanes().first_unset()
}
#[inline]
pub unsafe fn blank_run(at: *const u8) -> (usize, bool) {
    let v = unsafe { Bytes::load(at) };
    let newline = v.equal(b'\n');
    let blank = newline.or(v.equal(b' ')).or(v.equal(b'\t').or(v.equal(b'\r')));
    let n = blank.lanes().first_unset();
    (n, newline.lanes().any_below(n))
}
#[inline]
unsafe fn skip_until(mut at: *const u8, stop: impl Fn(Bytes) -> Bytes) -> *const u8 {
    loop {
        let found = stop(unsafe { Bytes::load(at) }).lanes();
        if found.any() {
            return unsafe { at.add(found.first()) };
        }
        at = unsafe { at.add(LANES) };
    }
}
#[inline]
pub unsafe fn to_newline(at: *const u8) -> *const u8 {
    unsafe { skip_until(at, |v| v.equal(b'\n').or(v.equal(0))) }
}
#[inline]
pub unsafe fn plain_run(start: *const u8) -> usize {
    let special = |v: Bytes| {
        let brace = v.equal(b'{').or(v.equal(b'}'));
        let quoting = v.equal(b'"').or(v.equal(b'\\'));
        quoting.or(v.equal(b'\n').or(v.equal(0))).or(brace)
    };
    unsafe { skip_until(start, special).offset_from(start) as usize }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_word_is_the_same_whatever_text_was_read_before() {
        let words: Vec<String> = (0..3000).flat_map(|i| [format!("w{i}"), format!("a_word_of_more_than_sixteen_bytes_{i}"), format!("{i}")]).chain(["fn", "x"].map(String::from)).collect();
        for text in [1 << 20, 10, 1 << 20, 100] {
            let mut cache = Cache::take(text);
            for w in words.iter().chain(&words) {
                assert_eq!(cache.any(w), Symbol::intern(w), "{w} in {text} bytes");
            }
            cache.give_back();
        }
        forget_and_ask(&words);
    }

    fn forget_and_ask(words: &[String]) {
        Cache::forget();
        let mut cache = Cache::take(1);
        assert!(words.iter().all(|w| cache.any(w) == Symbol::intern(w)));
    }
}
