
use crate::hash::hash_bytes;
use crate::image::{Root, Saved, Zone, lasting_room};
use crate::lock::Lock;
use std::alloc::Layout;
use std::sync::atomic::{AtomicPtr, AtomicU32, AtomicU64, Ordering};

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

const LINE: usize = 64;
const FIRST_TABLE: usize = 128;
const FIRST_OF_OWN: usize = 32;

#[derive(Clone, Copy)]
struct Table(*mut AtomicU64);
impl Table {
    fn new(len: usize) -> Table {
        debug_assert!(len.is_power_of_two());
        let l = Layout::array::<AtomicU64>(len).unwrap().align_to(LINE).unwrap();
        let p = unsafe { std::alloc::alloc_zeroed(l) }.cast::<AtomicU64>();
        if p.is_null() {
            std::alloc::handle_alloc_error(l);
        }
        Table(p.map_addr(|a| a | len.ilog2() as usize))
    }
    #[inline]
    fn slots(self) -> &'static [AtomicU64] {
        unsafe { std::slice::from_raw_parts(self.0.map_addr(|a| a & !(LINE - 1)), 1 << (self.0.addr() & (LINE - 1))) }
    }
    fn is_full(self, len: usize) -> bool {
        (len + 1) * 2 > self.slots().len()
    }
    fn is_of_std(self) -> bool {
        Zone::of(self.0.cast()) == Zone::Library
    }
    fn put(self, hash: u64, id: u32) {
        let slots = self.slots();
        let mut i = hash as usize & (slots.len() - 1);
        while slots[i].load(Ordering::Relaxed) != 0 {
            i = (i + 1) & (slots.len() - 1);
        }
        slots[i].store(tag(hash) << 32 | (id as u64 + 1), Ordering::Release);
    }
}
#[inline]
fn tag(hash: u64) -> u64 {
    hash >> 26 & u32::MAX as u64
}

#[repr(align(64))]
struct Shard {
    table: AtomicPtr<AtomicU64>,
    own: AtomicPtr<AtomicU64>,
    added: Lock<Added>,
}
struct Added {
    len: usize,
    own: usize,
    chunk: *mut u8,
    left: usize,
}
unsafe impl Send for Added {}
impl Shard {
    fn new(table: Table, len: usize) -> Shard {
        Shard { table: AtomicPtr::new(table.0), own: AtomicPtr::new(std::ptr::null_mut()), added: Lock::new(Added { len, own: 0, chunk: std::ptr::null_mut(), left: 0 }) }
    }
    #[inline]
    fn table(&self) -> Table {
        Table(self.table.load(Ordering::Acquire))
    }
    #[inline]
    fn own(&self) -> Option<Table> {
        let own = self.own.load(Ordering::Acquire);
        (!own.is_null()).then_some(Table(own))
    }
}

struct Interner {
    shards: [Shard; SHARDS],
    chunks: [AtomicPtr<Entry>; 20],
    next: AtomicU32,
}

impl Clone for Interner {
    fn clone(&self) -> Interner {
        let shards = self.shards.each_ref().map(|shard| {
            let added = shard.added.lock();
            Shard::new(self.together(shard, added.len), added.len)
        });
        Interner { shards, chunks: self.chunks.each_ref().map(|c| AtomicPtr::new(c.load(Ordering::Acquire))), next: AtomicU32::new(self.next.load(Ordering::Acquire)) }
    }
}

static INTERNER: Root<Interner> = Root::new(|| {
    let i = Interner::empty();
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

pub fn table() -> usize {
    INTERNER.get();
    INTERNER.address()
}

pub fn forget_all() {
    INTERNER.restore(0);
}

#[inline]
fn locate(id: u32) -> (usize, usize) {
    let v = id as usize / BASE + 1;
    let k = usize::BITS as usize - 1 - v.leading_zeros() as usize;
    (k, id as usize - BASE * ((1 << k) - 1))
}

impl Interner {
    fn empty() -> Interner {
        Interner {
            shards: std::array::from_fn(|_| Shard::new(Table::new(FIRST_TABLE), 0)),
            chunks: std::array::from_fn(|_| AtomicPtr::new(std::ptr::null_mut())),
            next: AtomicU32::new(0),
        }
    }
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
    fn copy(&self, from: Table, len: usize) -> Table {
        let to = Table::new(len);
        self.put_all(from, to);
        to
    }
    fn together(&self, shard: &Shard, len: usize) -> Table {
        let from = shard.table();
        let room = if from.is_full(len) { ((len + 1) * 2).next_power_of_two() } else { from.slots().len() };
        let to = self.copy(from, room);
        shard.own().into_iter().for_each(|own| self.put_all(own, to));
        to
    }
    fn put_all(&self, from: Table, to: Table) {
        for slot in from.slots().iter().map(|s| s.load(Ordering::Acquire)).filter(|s| *s != 0) {
            let id = slot as u32 - 1;
            to.put(self.entry(id).hash, id);
        }
    }
    #[inline]
    fn find_in(&self, shard: &Shard, s: &str, hash: u64) -> Option<Symbol> {
        self.find(shard.table(), s, hash).or_else(|| self.find(shard.own()?, s, hash))
    }
    #[inline]
    fn find(&self, table: Table, s: &str, hash: u64) -> Option<Symbol> {
        let slots = table.slots();
        let mut i = hash as usize & (slots.len() - 1);
        loop {
            let slot = unsafe { slots.get_unchecked(i) }.load(Ordering::Acquire);
            if slot == 0 {
                return None;
            }
            if slot >> 32 == tag(hash) {
                let id = slot as u32 - 1;
                let e = self.entry(id);
                if e.hash == hash && e.s == s {
                    return Some(Symbol(id));
                }
            }
            i = (i + 1) & (slots.len() - 1);
        }
    }
    #[inline]
    fn intern(&self, s: &str) -> Symbol {
        let hash = hash_bytes(s.as_bytes());
        let shard = &self.shards[(hash >> 58) as usize % SHARDS];
        self.find_in(shard, s, hash).unwrap_or_else(|| self.add(shard, s, hash, Table::is_of_std))
    }
    fn with_room(&self, shard: &Shard, added: &mut Added, stays: fn(Table) -> bool) -> Table {
        let table = shard.table();
        if table.is_full(added.len) {
            let larger = self.together(shard, added.len);
            shard.table.store(larger.0, Ordering::Release);
            shard.own.store(std::ptr::null_mut(), Ordering::Release);
            added.own = 0;
            return larger;
        }
        if !stays(table) {
            return table;
        }
        let own = match shard.own() {
            Some(own) if !own.is_full(added.own) => own,
            Some(own) => self.copy(own, own.slots().len() * 2),
            None => Table::new(FIRST_OF_OWN),
        };
        shard.own.store(own.0, Ordering::Release);
        added.own += 1;
        own
    }
    #[cold]
    #[inline(never)]
    fn add(&self, shard: &Shard, s: &str, hash: u64, stays: fn(Table) -> bool) -> Symbol {
        let mut added = shard.added.lock();
        if let Some(earlier) = self.find_in(shard, s, hash) {
            return earlier;
        }
        let table = self.with_room(shard, &mut added, stays);
        if added.chunk.is_null() || added.left < s.len() {
            let n = s.len().max(TEXTS_AT_ONCE);
            added.chunk = lasting_room(Layout::array::<u8>(n).unwrap());
            added.left = n;
        }
        let stored: &'static str = unsafe {
            std::ptr::copy_nonoverlapping(s.as_ptr(), added.chunk, s.len());
            let r = std::str::from_utf8_unchecked(std::slice::from_raw_parts(added.chunk, s.len()));
            added.chunk = added.chunk.add(s.len());
            added.left -= s.len();
            r
        };
        let id = self.next.fetch_add(1, Ordering::Relaxed);
        self.put(id, Entry { s: stored, hash });
        table.put(hash, id);
        added.len += 1;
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
    F16 = "f16", F32 = "f32", F64 = "f64", BOOL = "bool", CHAR = "char", STR = "str", PTR = "ptr", NEVER = "never", SIMD = "Simd",
    ALLOC = "Alloc", IO = "Io", FS = "Fs", OUT = "Out", ERR = "Err", INPUT = "In", PROC = "Proc", SIGNALS = "Signals",
    OPTION = "Option", SOME = "Some", NONE = "None", RESULT_TYPE = "Result", OK = "Ok",
    ITER = "Iter", VEC = "Vec", GHOST = "Ghost", ORDERING = "Ordering", LESS = "Less", EQUAL = "Equal", GREATER = "Greater",
    EQ = "Eq", ORD = "Ord", HASH = "Hash", DISPLAY = "Display", COPY = "Copy", CLONE = "Clone", PLAIN = "Plain", WORDWISE = "Wordwise", OWNED = "Owned", IS = "Is", LOOSE = "Loose", CSTR = "CStr", C_FUNCTION = "Function", C_TEXT = "c.text", C_LITERAL = "c.literal", C_CALL = "c.call", C_CHANGED = "c.changed", C_ALL_CHANGED = "c.all_changed", WSTR = "WStr", C_WIDE = "c.wide", BLANK = "Blank", BESIDE = "Beside", REF = "Ref", TRIED = "fuzz.tried", CONFINED = "Confined", OF_TASKS = "OfTasks",
    ADD = "Add", SUB = "Sub", MUL = "Mul", DIV = "Div", REM = "Rem", NEG = "Neg", INDEX = "Index",
    TYPE = "Type", CODE = "Code", TOKENS = "Tokens", MACRO_ERROR = "MacroError",
    DERIVE = "derive", INTRINSIC = "intrinsic", LANG = "lang", ROOT = "root", LACKS = "lacks", INLINE = "inline", COLD = "cold",
    FOREIGN = "foreign", ASM = "asm", OF_ASM = "of asm", PURE = "pure", READS = "reads", CHANGES = "changes", STACK = "stack", OUT_WORD = "out", USER = "user", WHEN = "when", UNION = "union", FLAGS = "flags", SYMBOL = "symbol", PACKED = "packed", OPTIONAL = "optional", NONE_FLAGS = "NONE", C_STRUCT = "c struct", C_UNION = "c union", C_OPAQUE = "c opaque", C_NUMBER = "c number", C_KEPT = "c kept", BITS_OF_C = "bits of c", C_IMPORT = "c import", C_OWN = "c own", THREAD = "thread", WEAK = "weak", SECTION = "section", BITS = "bits", AT_LOAD = "at_load", AT_UNLOAD = "at_unload",
    KEEPS_TYPE = "Keeps", PASSES_TYPE = "Passes", LETTER = "Letter", TRUSTED = "trusted", SMALL = "small", SHARED = "shared", EXCLUSIVE = "exclusive", RAW = "raw", LINEAR = "linear", ONCE = "once", STATIC = "static", BECOME = "become", LIKE = "like", COMES_FROM = "from", BY = "by", EXPECT = "expect", TEST = "test", LAW = "law", SAMPLED = "sampled", CASE = "case", ANY = "any", NOINLINE = "noinline", NEWER_CPU = "newer_cpu", WITHOUT_VECTORS = "without_vectors", NATIVE = "native", PARALLEL = "parallel", OVERLAPPING = "overlapping", ELSEWHERE = "elsewhere", KEEPS = "keeps", EMPTIES = "empties", GIVES_BACK = "gives_back", IN_TURNS = "in_turns", MOVES = "moves", NEVER_LOSES = "never_loses", CHECKED = "checked", ONLY_WITH = "only_with", INTERNAL = "internal", SEALED = "sealed", ORDERED = "ordered", FOLDED = "folded", ALIGN = "align", LENDS = "lends", FORMAT = "format",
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

    #[test]
    fn eight_threads_agree_about_names_while_tables_grow() {
        const THREADS: usize = 8;
        const NAMES: usize = 200_000;
        const APART: usize = 25_000;
        let name = |i: usize| format!("grows_{i:x}{}", &"_with_a_long_tail_of_words"[..i % 26]);
        let start = std::sync::Barrier::new(THREADS);
        let ids: Vec<Vec<u32>> = std::thread::scope(|s| {
            let threads: Vec<_> = (0..THREADS)
                .map(|t| {
                    let start = &start;
                    s.spawn(move || {
                        let mut ids = vec![u32::MAX; NAMES];
                        start.wait();
                        for k in 0..NAMES {
                            let i = (k + t / 2 * APART) % NAMES;
                            let id = Symbol::intern(&name(i));
                            assert_eq!(id.as_str(), name(i));
                            ids[i] = id.0;
                            let before = (k / 2 + t / 2 * APART) % NAMES;
                            assert_eq!(Symbol::intern(&name(before)).0, ids[before]);
                        }
                        ids
                    })
                })
                .collect();
            threads.into_iter().map(|t| t.join().unwrap()).collect()
        });
        assert!(ids.iter().all(|other| *other == ids[0]));
        let different: std::collections::HashSet<u32> = ids[0].iter().copied().collect();
        assert_eq!(different.len(), NAMES);
        let copy = INTERNER.get().clone();
        for i in 0..NAMES {
            let id = Symbol(ids[0][i]);
            assert_eq!((id.as_str(), id.stable_hash()), (&*name(i), hash_bytes(name(i).as_bytes())));
            assert!(copy.find_in(&copy.shards[(id.stable_hash() >> 58) as usize], &name(i), id.stable_hash()) == Some(id));
        }
    }

    #[test]
    fn names_beside_those_of_std_are_found_and_leave_its_tables_alone_until_these_are_full() {
        let i = Interner::empty();
        (0..5000).for_each(|n| _ = i.intern(&format!("std_{n}")));
        let numbers = |table: Table| table.slots().iter().map(|s| s.load(Ordering::Relaxed)).collect::<Vec<_>>();
        let before = i.shards.each_ref().map(|s| (s.table().0, numbers(s.table()), s.added.lock().len));
        let shard_of = |name: &str| (hash_bytes(name.as_bytes()) >> 58) as usize;
        let (mut ids, mut stayed, mut grown) = (vec![], 0, 0);
        for n in 0..60_000 {
            let name = format!("beside_{n}");
            let (at, hash) = (shard_of(&name), hash_bytes(name.as_bytes()));
            let shard = &i.shards[at];
            assert!(i.find_in(shard, &name, hash).is_none());
            let is_first = |table: Table| table.slots().len() <= 4 * FIRST_TABLE;
            let id = i.add(shard, &name, hash, is_first);
            assert!(i.add(shard, &name, hash, is_first) == id && i.entry(id.0).s == name);
            ids.push((name, id));
            let (table, all, len) = &before[at];
            if shard.table().0 == *table && all.len() <= 4 * FIRST_TABLE {
                assert!(numbers(shard.table()) == *all && shard.added.lock().len > *len);
                stayed += 1;
            } else {
                assert!(shard.own().is_none() || is_first(shard.table()));
                grown += 1;
            }
        }
        assert!(stayed > 1000 && grown > 1000, "{stayed} {grown}");
        let copy = i.clone();
        for (name, id) in &ids {
            let (at, hash) = (shard_of(name), hash_bytes(name.as_bytes()));
            assert!(i.find_in(&i.shards[at], name, hash) == Some(*id) && copy.find(copy.shards[at].table(), name, hash) == Some(*id));
        }
    }

    #[test]
    fn names_with_one_tag_and_place_are_told_apart() {
        let i = INTERNER.get();
        let table = Table::new(FIRST_TABLE);
        let hash = hash_bytes(b"Vec");
        table.put(hash, sym::OPTION.0);
        table.put(hash, sym::VEC.0);
        assert!(i.find(table, "Vec", hash) == Some(sym::VEC));
        assert!(i.find(table, "Vek", hash).is_none());
    }
}
