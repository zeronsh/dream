use dream_base::{Symbol, sym};

pub const FOR_STD: [Symbol; 16] = [sym::ONLY_WITH, sym::LACKS, sym::EXCLUSIVE, sym::RAW, sym::SHARED, sym::INTRINSIC, sym::LANG, sym::ROOT, sym::NATIVE, sym::INTERNAL, sym::SEALED, sym::MOVES, sym::NEVER_LOSES, sym::EMPTIES, sym::GIVES_BACK, sym::IN_TURNS];
pub const FOR_ALL: [Symbol; 26] = [sym::WITHOUT_VECTORS, sym::FOLDED, sym::NEWER_CPU, sym::BITS, sym::AT_LOAD, sym::AT_UNLOAD, sym::THREAD, sym::WEAK, sym::SECTION, sym::LENDS, sym::PACKED, sym::OPTIONAL, sym::SYMBOL, sym::ORDERED, sym::ALIGN, sym::SAMPLED, sym::CASE, sym::INLINE, sym::COLD, sym::NOINLINE, sym::PARALLEL, sym::OVERLAPPING, sym::ELSEWHERE, sym::KEEPS, sym::CHECKED, sym::FORMAT];

pub const FOR_TRUSTED: [Symbol; 10] = [sym::LACKS, sym::MOVES, sym::NEVER_LOSES, sym::ROOT, sym::EXCLUSIVE, sym::SEALED, sym::SHARED, sym::EMPTIES, sym::GIVES_BACK, sym::IN_TURNS];

pub const FOREIGN: Symbol = sym::FOREIGN;
pub const C_STRUCT: Symbol = sym::C_STRUCT;
pub const C_UNION: Symbol = sym::C_UNION;
pub const C_OPAQUE: Symbol = sym::C_OPAQUE;
pub const C_NUMBER: Symbol = sym::C_NUMBER;
pub const C_KEPT: Symbol = sym::C_KEPT;
pub const C_IMPORT: Symbol = sym::C_IMPORT;
pub const C_OWN: Symbol = sym::C_OWN;

pub const WITHOUT_ARGUMENTS: [Symbol; 21] = [sym::WITHOUT_VECTORS, sym::EXCLUSIVE, sym::FOLDED, sym::AT_LOAD, sym::AT_UNLOAD, sym::THREAD, sym::WEAK, sym::NEWER_CPU, sym::EMPTIES, sym::GIVES_BACK, sym::IN_TURNS, sym::PACKED, sym::OPTIONAL, sym::INLINE, sym::NOINLINE, sym::COLD, sym::CHECKED, sym::PARALLEL, sym::OVERLAPPING, sym::ELSEWHERE, sym::ORDERED];

pub fn is_of_the_language(name: Symbol) -> bool {
    let known = |n: Symbol| n == sym::DERIVE || FOR_ALL.contains(&n) || FOR_STD.contains(&n);
    known(name) || name == sym::TRUSTED || name == sym::SMALL || name.as_str().split_once('#').is_some_and(|(base, _)| known(Symbol::intern(base)))
}
