
use crate::hash::hash_bytes;
use crate::image::{Root, Saved, lasting_room};
use crate::lock::Lock;
use std::alloc::Layout;
use std::sync::atomic::{AtomicPtr, AtomicU32, Ordering};

#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
#[repr(transparent)]
pub struct Symbol(pub u32);

const SHARDS: usize = 64;
const BASE: usize = 4096;

#[derive(Clone, Copy)]
struct Entry {
    s: &'static str,
    hash: u64,
}
const TEXTS_AT_ONCE: usize = 2 << 10;

#[repr(align(64))]
struct Shard(Lock<ShardInner>);
impl Clone for Shard {
    fn clone(&self) -> Shard {
        let of = self.0.lock();
        Shard(Lock::new(ShardInner { table: of.table.clone(), len: of.len, chunk: std::ptr::null_mut(), left: 0 }))
    }
}
struct ShardInner {
    table: Vec<u32>,
    len: usize,
    chunk: *mut u8,
    left: usize,
}
unsafe impl Send for ShardInner {}

struct Interner {
    shards: [Shard; SHARDS],
    chunks: [AtomicPtr<Entry>; 20],
    next: AtomicU32,
}

impl Clone for Interner {
    fn clone(&self) -> Interner {
        Interner { shards: self.shards.clone(), chunks: self.chunks.each_ref().map(|c| AtomicPtr::new(c.load(Ordering::Acquire))), next: AtomicU32::new(self.next.load(Ordering::Acquire)) }
    }
}

static INTERNER: Root<Interner> = Root::new(|| {
    let i = Interner {
        shards: std::array::from_fn(|_| {
            Shard(Lock::new(ShardInner { table: vec![0; 128], len: 0, chunk: std::ptr::null_mut(), left: 0 }))
        }),
        chunks: std::array::from_fn(|_| AtomicPtr::new(std::ptr::null_mut())),
        next: AtomicU32::new(0),
    };
    for (n, s) in sym::ALL.iter().enumerate() {
        let got = i.intern(s);
        assert_eq!(got.0 as usize, n, "duplicate predefined symbol {s}");
    }
    i
});

pub fn saved() -> &'static dyn Saved {
    &INTERNER
}

pub fn settle() {
    INTERNER.settle();
}

#[inline]
fn locate(id: u32) -> (usize, usize) {
    let v = id as usize / BASE + 1;
    let k = usize::BITS as usize - 1 - v.leading_zeros() as usize;
    (k, id as usize - BASE * ((1 << k) - 1))
}

impl Interner {
    #[inline]
    fn entry(&self, id: u32) -> Entry {
        let (k, o) = locate(id);
        unsafe { *self.chunks[k].load(Ordering::Acquire).add(o) }
    }
    fn put(&self, id: u32, e: Entry) {
        let (k, o) = locate(id);
        let mut p = self.chunks[k].load(Ordering::Acquire);
        if p.is_null() {
            let fresh = lasting_room(Layout::array::<Entry>(BASE << k).unwrap()).cast::<Entry>();
            p = match self.chunks[k].compare_exchange(std::ptr::null_mut(), fresh, Ordering::AcqRel, Ordering::Acquire)
            {
                Ok(_) => fresh,
                Err(cur) => cur,
            };
        }
        unsafe { p.add(o).write(e) }
    }
    fn intern(&self, s: &str) -> Symbol {
        let h = hash_bytes(s.as_bytes());
        let mut g = self.shards[(h >> 58) as usize % SHARDS].0.lock();
        let mut mask = g.table.len() - 1;
        let mut i = h as usize & mask;
        loop {
            let t = g.table[i];
            if t == 0 {
                break;
            }
            let e = self.entry(t - 1);
            if e.hash == h && e.s == s {
                return Symbol(t - 1);
            }
            i = (i + 1) & mask;
        }
        if (g.len + 1) * 2 > g.table.len() {
            let mut nt = vec![0u32; g.table.len() * 2];
            mask = nt.len() - 1;
            for &t in g.table.iter().filter(|t| **t != 0) {
                let mut j = self.entry(t - 1).hash as usize & mask;
                while nt[j] != 0 {
                    j = (j + 1) & mask;
                }
                nt[j] = t;
            }
            g.table = nt;
            i = h as usize & mask;
            while g.table[i] != 0 {
                i = (i + 1) & mask;
            }
        }
        if g.chunk.is_null() || g.left < s.len() {
            let n = s.len().max(TEXTS_AT_ONCE);
            g.chunk = lasting_room(Layout::array::<u8>(n).unwrap());
            g.left = n;
        }
        let stored: &'static str = unsafe {
            std::ptr::copy_nonoverlapping(s.as_ptr(), g.chunk, s.len());
            let r = std::str::from_utf8_unchecked(std::slice::from_raw_parts(g.chunk, s.len()));
            g.chunk = g.chunk.add(s.len());
            g.left -= s.len();
            r
        };
        let id = self.next.fetch_add(1, Ordering::Relaxed);
        self.put(id, Entry { s: stored, hash: h });
        g.table[i] = id + 1;
        g.len += 1;
        Symbol(id)
    }
}

impl Symbol {
    pub fn is_known(self) -> bool {
        (self.0 as usize) < sym::ALL.len()
    }
    #[inline]
    pub fn intern(s: &str) -> Symbol {
        INTERNER.get().intern(s)
    }
    #[inline]
    pub fn as_str(self) -> &'static str {
        INTERNER.get().entry(self.0).s
    }
    #[inline]
    pub fn stable_hash(self) -> u64 {
        INTERNER.get().entry(self.0).hash
    }
}
impl std::fmt::Debug for Symbol {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}
impl std::fmt::Display for Symbol {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

macro_rules! symbols {
    ($($name:ident = $text:expr),* $(,)?) => {
        #[allow(non_upper_case_globals, non_camel_case_types, clippy::upper_case_acronyms)]
        pub mod sym {
            use super::Symbol;
            #[repr(u32)] enum Ids { $($name),* }
            $(pub const $name: Symbol = Symbol(Ids::$name as u32);)*
            pub(super) static ALL: &[&str] = &[$($text),*];
        }
    };
}
symbols! {
    KW_AS = "as", KW_ASSERT = "assert", KW_ASSUME = "assume", KW_BREAK = "break", KW_CATCH = "catch", KW_COMPTIME = "comptime", KW_CONST = "const", KW_CONTINUE = "continue", KW_DEFER = "defer", KW_ELSE = "else", KW_ENSURES = "ensures", KW_ENUM = "enum", KW_FAIL = "fail", KW_FAILS = "fails", KW_FALSE = "false", KW_FN = "fn", KW_FOR = "for", KW_GHOST = "ghost", KW_IF = "if", KW_IMPL = "impl", KW_IMPLIES = "implies", KW_IN = "in", KW_INVARIANT = "invariant", KW_IS = "is", KW_LET = "let", KW_LOOP = "loop", KW_MATCH = "match", KW_MOVE = "move", KW_MUT = "mut", KW_NEEDS = "needs", KW_PROVIDE = "provide", KW_PUB = "pub", KW_QUOTE = "quote", KW_REQUIRES = "requires", KW_RETURN = "return", KW_SERVICE = "service", KW_STRUCT = "struct", KW_TRAIT = "trait", KW_TRUE = "true", KW_TRY = "try", KW_TYPE = "type", KW_USE = "use", KW_VAR = "var", KW_WHERE = "where", KW_WHILE = "while", KW_YIELD = "yield", KW_FORALL = "forall", KW_EXISTS = "exists", KW_DECREASES = "decreases", KW_MACRO = "macro",
    EMPTY = "", UNDERSCORE = "_", SELF_VALUE = "self", SELF_TYPE = "Self", RESULT = "result", OLD = "old",
    LEN = "len", MAIN = "main", STD = "std", PRELUDE = "prelude",
    I8 = "i8", I16 = "i16", I32 = "i32", I64 = "i64", ISIZE = "isize",
    U8 = "u8", U16 = "u16", U32 = "u32", U64 = "u64", USIZE = "usize",
    F32 = "f32", F64 = "f64", BOOL = "bool", CHAR = "char", STR = "str", PTR = "ptr", NEVER = "never", SIMD = "Simd",
    ALLOC = "Alloc", IO = "Io", FS = "Fs", OUT = "Out", ERR = "Err",
    OPTION = "Option", SOME = "Some", NONE = "None", RESULT_TYPE = "Result", OK = "Ok",
    ITER = "Iter", VEC = "Vec", GHOST = "Ghost", ORDERING = "Ordering", LESS = "Less", EQUAL = "Equal", GREATER = "Greater",
    EQ = "Eq", ORD = "Ord", HASH = "Hash", DISPLAY = "Display", COPY = "Copy", PLAIN = "Plain", OWNED = "Owned", IS = "Is", LOOSE = "Loose", CSTR = "CStr", C_FUNCTION = "Function", C_TEXT = "c.text", C_LITERAL = "c.literal", C_CALL = "c.call", C_CHANGED = "c.changed", C_ALL_CHANGED = "c.all_changed", WSTR = "WStr", C_WIDE = "c.wide", BLANK = "Blank", BESIDE = "Beside", REF = "Ref",
    ADD = "Add", SUB = "Sub", MUL = "Mul", DIV = "Div", REM = "Rem", NEG = "Neg", INDEX = "Index",
    TYPE = "Type", CODE = "Code", TOKENS = "Tokens", MACRO_ERROR = "MacroError",
    DERIVE = "derive", INTRINSIC = "intrinsic", LANG = "lang", ROOT = "root", LACKS = "lacks", INLINE = "inline", COLD = "cold",
    FOREIGN = "foreign", ASM = "asm", OF_ASM = "of asm", PURE = "pure", READS = "reads", CHANGES = "changes", STACK = "stack", OUT_WORD = "out", USER = "user", WHEN = "when", UNION = "union", FLAGS = "flags", SYMBOL = "symbol", PACKED = "packed", OPTIONAL = "optional", NONE_FLAGS = "NONE", C_STRUCT = "c struct", C_UNION = "c union", C_OPAQUE = "c opaque", C_NUMBER = "c number", C_KEPT = "c kept", C_IMPORT = "c import", C_OWN = "c own", THREAD = "thread", WEAK = "weak", SECTION = "section", BITS = "bits", AT_LOAD = "at_load", AT_UNLOAD = "at_unload",
    KEEPS_TYPE = "Keeps", PASSES_TYPE = "Passes", LETTER = "Letter", TRUSTED = "trusted", SMALL = "small", SHARED = "shared", EXCLUSIVE = "exclusive", RAW = "raw", LINEAR = "linear", ONCE = "once", STATIC = "static", BECOME = "become", LIKE = "like", COMES_FROM = "from", BY = "by", EXPECT = "expect", TEST = "test", LAW = "law", SAMPLED = "sampled", CASE = "case", ANY = "any", NOINLINE = "noinline", NEWER_CPU = "newer_cpu", WITHOUT_VECTORS = "without_vectors", NATIVE = "native", PARALLEL = "parallel", OVERLAPPING = "overlapping", KEEPS = "keeps", EMPTIES = "empties", GIVES_BACK = "gives_back", MOVES = "moves", NEVER_LOSES = "never_loses", CHECKED = "checked", ONLY_WITH = "only_with", INTERNAL = "internal", SEALED = "sealed", ORDERED = "ordered", FOLDED = "folded", ALIGN = "align", LENDS = "lends",
    FROM = "From", STRING = "String", MAP = "Map", SET = "Set", SORTED = "sorted", PERMUTATION = "permutation",
    CMP = "cmp", EQ_FN = "eq", NE_FN = "ne", LT_FN = "lt", LE_FN = "le", GT_FN = "gt", GE_FN = "ge", FMT_WITH = "fmt_with", DEBUG_FN = "debug", NEW = "new", NEXT = "next", FMT = "fmt", WRITE = "write", RANGE = "Range", VIEW = "view",
}

#[cfg(test)]
mod tests {
    use super::*;
    #[test]
    fn interns() {
        assert_eq!(sym::VEC.as_str(), "Vec");
        assert_eq!(Symbol::intern("Vec"), sym::VEC);
        let ids: Vec<Vec<Symbol>> = std::thread::scope(|s| {
            (0..8)
                .map(|_| s.spawn(|| (0..20000).map(|i| Symbol::intern(&format!("n{i}"))).collect()))
                .collect::<Vec<_>>()
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect()
        });
        for v in &ids {
            assert_eq!(v, &ids[0]);
        }
        assert_eq!(ids[0][19999].as_str(), "n19999");
    }
}
