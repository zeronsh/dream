use dream_ast::token::{KEYWORD_COUNT, TokenKind};
use dream_base::Symbol;
use dream_base::hash::hash_bytes;
use std::arch::x86_64::*;
use std::cell::Cell;

pub const PAD: usize = 64;
const SHORT_BITS: u32 = 12;
const LONG_BITS: u32 = 9;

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
    if !radix && (exponent || matches!(&text[digits..], b"f32" | b"f64")) { TokenKind::Float } else { TokenKind::Int }
}

impl Cache {
    pub fn take() -> Box<Cache> {
        CACHE.take().unwrap_or_else(|| {
            let empty = Short { lo: 0, hi: 0, sym: dream_base::sym::EMPTY, kind: TokenKind::Ident };
            Box::new(Cache { short: vec![empty; 1 << SHORT_BITS].into(), long: vec![(0, dream_base::sym::EMPTY); 1 << LONG_BITS].into() })
        })
    }
    pub fn give_back(self: Box<Cache>) {
        CACHE.set(Some(self));
    }

    #[inline]
    pub unsafe fn short(&mut self, at: *const u8, len: usize) -> (Symbol, TokenKind) {
        unsafe {
            let v = _mm_and_si128(_mm_loadu_si128(at.cast()), _mm_loadu_si128(LOW_BYTES.0.as_ptr().add(16 - len).cast()));
            let lo = _mm_cvtsi128_si64(v) as u64;
            let hi = _mm_cvtsi128_si64(_mm_unpackhi_epi64(v, v)) as u64;
            let h = (lo ^ hi.rotate_left(29)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            let e = self.short.get_unchecked_mut((h >> (64 - SHORT_BITS)) as usize);
            if e.lo == lo && e.hi == hi {
                return (e.sym, e.kind);
            }
            miss(e, lo, hi, std::slice::from_raw_parts(at, len))
        }
    }
    pub fn long(&mut self, s: &str) -> Symbol {
        let h = hash_bytes(s.as_bytes());
        let e = &mut self.long[(h >> (64 - LONG_BITS)) as usize];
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

struct LowBytes([u8; 32]);
static LOW_BYTES: LowBytes = LowBytes({
    let mut t = [0u8; 32];
    let mut i = 0;
    while i < 16 {
        t[i] = 0xff;
        i += 1;
    }
    t
});

pub fn padded(src: &str) -> Vec<u8> {
    let mut b = BUFFER.take();
    b.clear();
    b.reserve(src.len() + PAD);
    b.extend_from_slice(src.as_bytes());
    b.extend_from_slice(&[0; PAD]);
    b
}
pub fn recycle(b: Vec<u8>) {
    if b.capacity() <= 16 << 20 {
        BUFFER.set(b);
    }
}

#[inline]
unsafe fn below(v: __m128i, lo: u8, n: u8) -> __m128i {
    unsafe {
        let x = _mm_sub_epi8(v, _mm_set1_epi8(lo as i8));
        _mm_cmpeq_epi8(_mm_min_epu8(x, _mm_set1_epi8(n as i8 - 1)), x)
    }
}
#[inline]
pub unsafe fn word_len(at: *const u8) -> usize {
    unsafe {
        let v = _mm_loadu_si128(at.cast());
        let letter = below(_mm_or_si128(v, _mm_set1_epi8(0x20)), b'a', 26);
        let digit = below(v, b'0', 10);
        let under = _mm_cmpeq_epi8(v, _mm_set1_epi8(b'_' as i8));
        let m = _mm_movemask_epi8(_mm_or_si128(_mm_or_si128(letter, digit), under)) as u32;
        (!m).trailing_zeros() as usize
    }
}
#[inline]
pub unsafe fn blank_run(at: *const u8) -> (usize, bool) {
    unsafe {
        let v = _mm_loadu_si128(at.cast());
        let nl = _mm_cmpeq_epi8(v, _mm_set1_epi8(b'\n' as i8));
        let sp = _mm_cmpeq_epi8(v, _mm_set1_epi8(b' ' as i8));
        let tab = _mm_or_si128(_mm_cmpeq_epi8(v, _mm_set1_epi8(b'\t' as i8)), _mm_cmpeq_epi8(v, _mm_set1_epi8(b'\r' as i8)));
        let m = _mm_movemask_epi8(_mm_or_si128(_mm_or_si128(nl, sp), tab)) as u32;
        let n = (!m).trailing_zeros();
        (n as usize, _mm_movemask_epi8(nl) as u32 & ((1 << n) - 1) != 0)
    }
}
#[inline]
pub unsafe fn to_newline(mut at: *const u8) -> *const u8 {
    unsafe {
        loop {
            let v = _mm_loadu_si128(at.cast());
            let m = _mm_movemask_epi8(_mm_or_si128(_mm_cmpeq_epi8(v, _mm_set1_epi8(b'\n' as i8)), _mm_cmpeq_epi8(v, _mm_setzero_si128()))) as u32;
            if m != 0 {
                return at.add(m.trailing_zeros() as usize);
            }
            at = at.add(16);
        }
    }
}
#[inline]
pub unsafe fn plain_run(start: *const u8) -> usize {
    unsafe {
        let mut at = start;
        loop {
            let v = _mm_loadu_si128(at.cast());
            let brace = _mm_or_si128(_mm_cmpeq_epi8(v, _mm_set1_epi8(b'{' as i8)), _mm_cmpeq_epi8(v, _mm_set1_epi8(b'}' as i8)));
            let a = _mm_or_si128(_mm_cmpeq_epi8(v, _mm_set1_epi8(b'"' as i8)), _mm_cmpeq_epi8(v, _mm_set1_epi8(b'\\' as i8)));
            let b = _mm_or_si128(_mm_cmpeq_epi8(v, _mm_set1_epi8(b'\n' as i8)), _mm_cmpeq_epi8(v, _mm_setzero_si128()));
            let m = _mm_movemask_epi8(_mm_or_si128(_mm_or_si128(a, b), brace)) as u32;
            if m != 0 {
                return at.add(m.trailing_zeros() as usize).offset_from(start) as usize;
            }
            at = at.add(16);
        }
    }
}
